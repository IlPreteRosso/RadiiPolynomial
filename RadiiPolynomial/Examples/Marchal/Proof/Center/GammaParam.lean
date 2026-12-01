import RadiiPolynomial.Examples.Marchal.Proof.Center.ParamDecode
import RadiiPolynomial.Examples.Marchal.Proof.Center.GammaObservation

/-! The packed identity for the nonlinear anchor interpreted in the
parameter Banach algebra with its Laurent offsets and scale powers. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.PackedPolynomial
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

def gDecoded (e : Expr) (t z : ℕ) : Parameters :=
  pScalar (((scaleNat:ℂ)^z)⁻¹) * pAtom (-(t:ℤ)) * pEval e.poly

theorem gDecoded_add (e f : Expr) (t z : ℕ) :
    gDecoded (e.add f) t z = gDecoded e t z + gDecoded f t z := by
  simp only [gDecoded,Expr.poly,map_add,mul_add]

theorem gDecoded_mul (e f : Expr) (s t v w : ℕ) :
    gDecoded (e.mul f) (s+t) (v+w) = gDecoded e s v * gDecoded f t w := by
  simp only [gDecoded,Expr.poly,map_mul,pow_add,mul_inv_rev,Nat.cast_add,neg_add,pAtom_add]
  ring

theorem pEval_X : pEval Polynomial.X = pAtom 1 := by simp [pEval]

theorem pEval_C (c : ℤ) : pEval (Polynomial.C c) = pScalar (c:ℂ) := by
  simp [pEval,pScalar]

theorem gDecoded_scale (c : ℤ) (e : Expr) (t v : ℕ) :
    gDecoded (constMul c e) t v = pScalar (c:ℂ)*gDecoded e t v := by
  simp only [gDecoded,constMul,Expr.poly,map_mul,pEval_C]
  ring

theorem gDecoded_shift (e : Expr) (s t v : ℕ) :
    gDecoded (.shift s e) (t+s) v = gDecoded e t v := by
  simp only [gDecoded,Expr.poly,map_mul,map_pow,pEval_X,pAtom_pow,Nat.cast_add,neg_add]
  have h : -(t:ℤ) + -(s:ℤ) + (s:ℤ) = -(t:ℤ) := by omega
  calc
    _ = pScalar (((scaleNat:ℂ)^v)⁻¹) *
        (pAtom (-(t:ℤ)+ -(s:ℤ))*pAtom (s:ℤ))*pEval e.poly := by ring
    _ = _ := by rw [← pAtom_add,h]

private theorem scale_cancel (v : ℕ) :
    pScalar (scale:ℂ) * pScalar (((scaleNat:ℂ)^(v+1))⁻¹) =
      pScalar (((scaleNat:ℂ)^v)⁻¹) := by
  rw [← map_mul]
  congr 1
  have hn : (scaleNat:ℂ) ≠ 0 := by norm_num [scaleNat]
  rw [show (scale:ℂ)=(scaleNat:ℂ) by norm_num [scale,scaleNat],pow_succ,mul_inv_rev]
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]

private theorem remove_scale (e : Expr) (t v : ℕ) :
    gDecoded (constMul scale e) t (v+1) = gDecoded e t v := by
  rw [gDecoded_scale]
  unfold gDecoded
  rw [← mul_assoc,← mul_assoc,scale_cancel]

def gammaInput (f : ℤ → ℤ) : Parameters := gDecoded (expressionTable (arrayInp f)) 20 1

theorem gammaDecoded :
    gDecoded gammaNumerator 100 5 =
      (gammaInput wCoeff)^2 * ((gammaInput (evenShiftCoeff 4))^2 +
        pScalar 3*(gammaInput oddShiftCoeff)^2 +
        gammaInput aCoeff*(gammaInput (evenShiftCoeff 286))^2) - 1 := by
  unfold gammaNumerator
  dsimp
  rw [gDecoded_add,gDecoded_add]
  have hQ : gDecoded
      (.shift 20 (constMul scale
        (((expressionTable (arrayInp wCoeff)).mul (expressionTable (arrayInp wCoeff))).mul
          (((expressionTable (arrayInp (evenShiftCoeff 4))).mul
            (expressionTable (arrayInp (evenShiftCoeff 4)))).add
            (constMul 3 ((expressionTable (arrayInp oddShiftCoeff)).mul
              (expressionTable (arrayInp oddShiftCoeff)))))))) 100 5 =
      (gammaInput wCoeff)^2 * ((gammaInput (evenShiftCoeff 4))^2 +
        pScalar 3*(gammaInput oddShiftCoeff)^2) := by
    rw [show 100=80+20 by decide,gDecoded_shift,show 5=4+1 by decide,remove_scale]
    rw [show 80=40+40 by decide,show 4=2+2 by decide,gDecoded_mul,gDecoded_add,gDecoded_scale]
    simp only [show 40=20+20 by decide,show 2=1+1 by decide,gDecoded_mul]
    norm_num [gammaInput,pow_two]
  have hP :
      gDecoded (((expressionTable (arrayInp wCoeff)).mul (expressionTable (arrayInp wCoeff))).mul
        (expressionTable (arrayInp aCoeff)) |>.mul
          ((expressionTable (arrayInp (evenShiftCoeff 286))).mul
            (expressionTable (arrayInp (evenShiftCoeff 286))))) 100 5 =
        gammaInput wCoeff ^ 2 * gammaInput aCoeff * gammaInput (evenShiftCoeff 286) ^ 2 := by
    rw [show 100=60+40 by decide,show 5=3+2 by decide,gDecoded_mul]
    rw [show 60=40+20 by decide,show 3=2+1 by decide,gDecoded_mul]
    simp only [show 40=20+20 by decide,show 2=1+1 by decide,gDecoded_mul,gammaInput]
    rw [show (1:ℕ)+1=2 by decide,pow_two,pow_two]
  have hOne : gDecoded (.shift 100 (.const (-scale^5))) 100 5 = -1 := by
    rw [show (100:ℕ) = 0+100 from rfl,gDecoded_shift]
    have hS : (scaleNat:ℂ)≠0 := by norm_num [scaleNat]
    have hs : (scale:ℂ)=(scaleNat:ℂ) := by norm_num [scale,scaleNat]
    simp only [gDecoded,Nat.cast_zero,neg_zero,pAtom,←one_eq_single_zero,mul_one,
      Expr.poly,pEval_C,Int.cast_pow,hs,map_neg]
    rw [mul_neg,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hS),map_one]
  rw [hQ,hP,hOne]
  ring

theorem gDecoded_table (a : Array ℤ) (ha : a.size≠0) (t z : ℕ) :
    gDecoded (expressionTable a) t z =
      ∑ i ∈ Finset.range a.size, (single ((i:ℤ)-t)
        ((((scaleNat:ℂ)^z)⁻¹) * (a[i]?.getD 0:ℂ)) : Parameters) := by
  unfold gDecoded
  rw [pEval_table _ ha,mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pAtom,single_mul_single,one_mul,pScalar_single,show -(t:ℤ)+(i:ℤ)=(i:ℤ)-t by omega]

theorem gammaInput_synth (f : ℤ → ℤ) :
    gammaInput f = paramSynth 20 (fun n => (scaleNat:ℂ)⁻¹*(f n:ℂ)) := by
  unfold gammaInput
  rw [gDecoded_table _ (by simp [arrayInp])]
  unfold paramSynth
  simp only [arrayInp,Array.size_ofFn,pow_one]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
