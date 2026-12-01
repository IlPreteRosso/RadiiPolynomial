import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PrimitiveModels
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.MultiplierWitness

/-! Interpret the signed grouped derivative multipliers by finite
rectangles and their weighted coefficient realizations. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def scalarModel (z : ℤ) : Model (centered 0 0 1 (fun _ _ => (z,0))) :=
  centeredModel 0 0 0 (fun _ _ => (z,0)) (by decide)

theorem scalarModel_value (z : ℤ) : (scalarModel z).value = Rmap (z:ℂ) := by
  rw [← mul_one (Rmap (z:ℂ)),←atom_zero,Rmap_atom]
  change (Primitive.model ⟨0,0,0,fun _ _ => (z,0)⟩ (by change (0:ℕ)<701; decide)).value = _
  rw [primitiveModel_rectangle]
  simp [rectangle,signedIndex,gauss]
  rfl

def factorsRect (collapse : Bool) : List Factor → Rect
  | [] => centered 0 0 1 (fun _ _ => (1,0))
  | f::rest => (observedPrimitive collapse f).rect.mul (factorsRect collapse rest)

def factorsModel (collapse : Bool) (l : List Factor) : Model (factorsRect collapse l) :=
  match l with
  | [] => scalarModel 1
  | f::rest => (observedPrimitiveModel collapse f).mul (factorsModel collapse rest)

def atZeroHom : Family →A[ℂ] Family :=
  (embSnd timeWeight parameterWeight).comp timeZero

theorem atZeroHom_apply (z : Family) : atZeroHom z = atTimeZero z := rfl

theorem observed_product_value (collapse : Bool) (l : List Factor) :
    (factorsModel collapse l).value =
      if collapse then atZeroHom (factorsValue roundedDelta regeneratedAmbient l)
      else factorsValue roundedDelta regeneratedAmbient l := by
  induction l with
  | nil =>
    change (scalarModel 1).value = if collapse then atZeroHom 1 else 1
    rw [scalarModel_value]
    cases collapse <;> simp [Rmap]
  | cons f rest ih =>
    change ((observedPrimitiveModel collapse f).mul (factorsModel collapse rest)).value = _
    rw [Model.value_mul (observedPrimitiveModel collapse f) (factorsModel collapse rest),ih,
      observedPrimitiveModel_value]
    cases collapse <;> simp [factorsValue,atZeroHom_apply,map_mul]

def collapseObservation (p : Observation) : Bool :=
  decide (p=Observation.atZero)

def termsRect (s : Observation) : List SignedTerm → Rect
  | [] => centered 0 0 1 (fun _ _ => (0,0))
  | t::l => ((factorsRect (collapseObservation s) t.otherFactors).scale t.sign).add (termsRect s l)

def termsModel (s : Observation) (l : List SignedTerm) : Model (termsRect s l) :=
  match l with
  | [] => scalarModel 0
  | t::rest =>
    ((factorsModel (collapseObservation s) t.otherFactors).scale t.sign).add (termsModel s rest)

def termMultiplier (s : Observation) (t : SignedTerm) : Family :=
  let z := factorsValue roundedDelta regeneratedAmbient t.otherFactors
  (t.sign:ℂ) • (if collapseObservation s then atZeroHom z else z)

theorem termsModel_value (s : Observation) (l : List SignedTerm) :
    (termsModel s l).value = (l.map (termMultiplier s)).sum := by
  induction l with
  | nil =>
    change (scalarModel 0).value = 0
    rw [scalarModel_value,Int.cast_zero,map_zero]
  | cons t l ih =>
    change (((factorsModel (collapseObservation s) t.otherFactors).scale t.sign).add
      (termsModel s l)).value = _
    rw [Model.value_add _ (termsModel s l),Model.value_scale,observed_product_value,ih]
    simp [termMultiplier,Algebra.smul_def,Rmap]

def selectedTerms (j : Fin 10) (s : Observation) (f : Factor) : List SignedTerm :=
  (rowTerms j).filter fun t => decide (t.observation=s ∧ t.argument=f)

def groupRect (j : Fin 10) (s : Observation) (f : Factor) : Rect :=
  termsRect s (selectedTerms j s f)

def groupModel (j : Fin 10) (s : Observation) (f : Factor) : Model (groupRect j s f) :=
  termsModel s (selectedTerms j s f)

theorem groupModel_value (j : Fin 10) (s : Observation) (f : Factor) :
    (groupModel j s f).value = ((selectedTerms j s f).map (termMultiplier s)).sum :=
  termsModel_value _ _

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
