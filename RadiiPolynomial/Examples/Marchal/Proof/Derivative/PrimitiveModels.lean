import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DerivativeTerms
import RadiiPolynomial.Examples.Marchal.Proof.Center.AnchorRows

/-! Exact rectangles for all multiplier factors at the regenerated centre.
The time-zero case collapses the primitive before multiplication. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

structure Primitive where
  k : ℕ
  n : ℕ
  bits : ℕ
  numerator : ℤ → ℤ → ℤ×ℤ

def primitive (f : Factor) : Primitive :=
  match f with
  | .state j => ⟨band j.val,20,80,center j.val⟩
  | .delay s j => ⟨band j.val,20,161,deltaNum s j.val⟩
  | .reflected j => ⟨band j.val,20,80,fun k => center j.val (-k)⟩
  | .frequency => ⟨0,1,2,fun _ n => (if n=0 then 2 else -1,0)⟩

def Primitive.rect (p : Primitive) : Rect :=
  centered p.k p.n (2^p.bits) p.numerator

def Primitive.model (p : Primitive) (hp : 2*p.k<W) : Model p.rect :=
  centeredModel p.k p.n p.bits p.numerator hp

private theorem primitive_band_width (j : ℕ) : 2*band j<W := by
  have h := band_le j
  change 2*band j<701
  omega

theorem primitive_width (f : Factor) : 2*(primitive f).k<W := by
  cases f with
  | state j => exact primitive_band_width j.val
  | delay s j => exact primitive_band_width j.val
  | reflected j => exact primitive_band_width j.val
  | frequency => decide

def primitiveModel (f : Factor) : Model (primitive f).rect :=
  (primitive f).model (primitive_width f)

theorem primitiveModel_value (f : Factor) :
    (primitiveModel f).value = factorValue roundedDelta f regeneratedAmbient := by
  cases f with
  | state j =>
    simp only [factorValue,factorLinear,rowProject,factorConstant,add_zero]
    rfl
  | reflected j =>
    change (reflectM j.val).value = timeReflect (regenerated j)+0
    rw [reflectM_value,add_zero]
    rfl
  | frequency =>
    change omegaM.value = 0 + RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
    rw [omegaM_value,zero_add]
  | delay s j =>
    have h : (primitiveModel (.delay s j)).value = (deltaM s j.val).value := by
      apply ext_toRealSeq
      funext p
      rw [deltaM_coeff]
      exact centeredModel_coeff _ _ _ _ _ _
    rw [h,deltaM_value]
    change roundedDelta s (regenerated j) = roundedDelta s (regenerated j)+0
    rw [add_zero]

def sumTime (k : ℕ) (f : ℤ → ℤ → ℤ×ℤ) (n : ℤ) : ℤ×ℤ :=
  (∑ j ∈ Finset.range (2*k+1), (f ((j:ℤ)-k) n).1,
   ∑ j ∈ Finset.range (2*k+1), (f ((j:ℤ)-k) n).2)

def Primitive.atZero (p : Primitive) : Primitive :=
  ⟨0,p.n,p.bits,fun _ => sumTime p.k p.numerator⟩

theorem Primitive.atZero_width (p : Primitive) : 2*p.atZero.k<W := by
  change (0:ℕ)<701
  decide

theorem primitiveModel_rectangle (p : Primitive) (hp : 2*p.k<W) :
    (p.model hp).value = rectangle p.k p.n (fun (k,n) =>
      ((2:ℂ)^p.bits)⁻¹ * gauss (p.numerator k n).1 (p.numerator k n).2) := by
  apply ext_toRealSeq
  funext q
  rw [rectangle_coeff]
  exact centeredModel_coeff _ _ _ _ _ _

theorem primitive_collapse (p : Primitive) (hp : 2*p.k<W) :
    (p.atZero.model p.atZero_width).value=atTimeZero (p.model hp).value := by
  rw [primitiveModel_rectangle,primitiveModel_rectangle,atTimeZero,timeZero_rectangle,
    embed_paramSynth]
  change rectangle 0 p.n (fun r =>
      ((2:ℂ)^p.bits)⁻¹ * gauss (sumTime p.k p.numerator r.2).1 (sumTime p.k p.numerator r.2).2) =
    rectangle 0 p.n (fun r => ∑ i ∈ Finset.range (2*p.k+1),
      ((2:ℂ)^p.bits)⁻¹ * gauss (p.numerator ((i:ℤ)-p.k) r.2).1
        (p.numerator ((i:ℤ)-p.k) r.2).2)
  congr 1
  funext r
  unfold sumTime gauss
  push_cast
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]

def observedPrimitive (b : Bool) (f : Factor) : Primitive :=
  if b then (primitive f).atZero else primitive f

theorem observedPrimitive_width (b : Bool) (f : Factor) :
    2*(observedPrimitive b f).k<W := by
  cases b
  · exact primitive_width f
  · exact (primitive f).atZero_width

def observedPrimitiveModel (b : Bool) (f : Factor) : Model (observedPrimitive b f).rect :=
  (observedPrimitive b f).model (observedPrimitive_width b f)

theorem observedPrimitiveModel_value (b : Bool) (f : Factor) :
    (observedPrimitiveModel b f).value =
      if b then atTimeZero (factorValue roundedDelta f regeneratedAmbient)
      else factorValue roundedDelta f regeneratedAmbient := by
  cases b
  · exact primitiveModel_value f
  · change ((primitive f).atZero.model _).value = _
    rw [primitive_collapse _ (primitive_width f)]
    change atTimeZero (primitiveModel f).value = _
    rw [primitiveModel_value]
    rfl

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
