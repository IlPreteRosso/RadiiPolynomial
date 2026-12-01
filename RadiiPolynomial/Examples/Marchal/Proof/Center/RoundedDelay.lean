import RadiiPolynomial.Examples.Marchal.Proof.Signed.CenterBudget
import RadiiPolynomial.Examples.Marchal.Proof.Family.DelayConstants
import RadiiPolynomial.Examples.Marchal.Proof.Family.FamilyResidual

/-! The dyadic phase table as a bounded operator, and its error relative
to the literal order-three delays. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal RadiiPolynomial.Examples.Marchal.Internal.DelayConstants
open Complex (I)

noncomputable section

def delayError : ℝ := 1/(2*(scaleNat:ℝ))

theorem delayError_nonneg : 0 ≤ delayError := by unfold delayError; positivity

def exactSymbol (s k : ℤ) : ℂ := 1 - phase ((s:ℝ)*angle) k

def roundedSymbol (s k : ℤ) : ℂ :=
  let r := (s*k)%3
  if r=0 then 0 else (3:ℂ)/2 +
    (if r=1 then (((roundedSqrt3/2:ℝ):ℂ))*I else -(((roundedSqrt3/2:ℝ):ℂ))*I)

theorem exactSymbol_le (s k : ℤ) : ‖exactSymbol s k‖ ≤ 2 := by
  unfold exactSymbol
  exact (norm_sub_le _ _).trans (by rw [norm_one,phase_norm]; norm_num)

private theorem sq_rounded : roundedSqrt3^2 ≤ (3:ℝ) := by
  have hl : 0 ≤ roundedSqrt3 := by unfold roundedSqrt3; positivity
  have hh := sub_nonneg.mp roundedSqrt3_error.1
  apply (Real.le_sqrt hl (by norm_num)).1 hh

private theorem roundAux (positive : Bool) :
    ‖(3:ℂ)/2 + (if positive then (((roundedSqrt3/2:ℝ):ℂ))*I
      else -(((roundedSqrt3/2:ℝ):ℂ))*I)‖ ≤ 2 := by
  have hs := sq_rounded
  have hRe : (3:ℂ).re = 3 := rfl
  have hIm : (3:ℂ).im = 0 := rfl
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm]
  cases positive <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im, Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, hRe,hIm,
      Complex.I_re,Complex.I_im] <;> nlinarith

theorem roundedSymbol_le (s k : ℤ) : ‖roundedSymbol s k‖ ≤ 2 := by
  unfold roundedSymbol
  dsimp
  split
  · simp
  · by_cases h : (s*k)%3=1
    · simpa only [h,ite_true] using roundAux true
    · simpa only [h,ite_false, Bool.false_eq_true] using roundAux false

private theorem phase_scaling (s k : ℤ) :
    phase ((s:ℝ)*angle) k = phase angle (s*k) := by
  unfold phase
  push_cast
  congr 1
  ring

private theorem oneAxisError :
    ‖((((Real.sqrt 3-roundedSqrt3)/2:ℝ):ℂ))*I‖ ≤ delayError := by
  have h : 0 ≤ (Real.sqrt 3-roundedSqrt3)/2 := by linarith [roundedSqrt3_error.1]
  rw [norm_mul, Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg h]
  unfold delayError
  rw [show 2*(scaleNat:ℝ) = (scaleNat:ℝ)*2 by ring, ← div_div]
  exact div_le_div_of_nonneg_right roundedSqrt3_error.2 (by norm_num : (0:ℝ) ≤ 2)

theorem roundSymbol_error (s k : ℤ) : ‖exactSymbol s k - roundedSymbol s k‖ ≤ delayError := by
  unfold exactSymbol roundedSymbol
  dsimp
  rw [phase_scaling,phase_angle_mod]
  by_cases h : (s*k)%3=0
  · simp [h,delayError_nonneg]
  · by_cases h₁ : (s*k)%3=1
    · rw [h₁]
      norm_num [root₁]
      convert oneAxisError using 1
      push_cast
      ring
    · simp only [h,h₁,ite_false, root₂]
      rw [show (1 - (-1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I) -
          ((3:ℂ)/2 + -(((roundedSqrt3/2:ℝ):ℂ))*I)) =
          -((((Real.sqrt 3-roundedSqrt3)/2:ℝ):ℂ))*I by
        push_cast
        ring, neg_mul,norm_neg]
      exact oneAxisError

def exactDelta (s : ℤ) : Family →L[ℂ] Family := diagCLM (fun p => exactSymbol s p.1) 2 (fun p => exactSymbol_le s p.1)

def roundedDelta (s : ℤ) : Family →L[ℂ] Family := diagCLM (fun p => roundedSymbol s p.1) 2 (fun p => roundedSymbol_le s p.1)

theorem norm_exactDelta_le (s : ℤ) : ‖exactDelta s‖ ≤ 2 :=
  norm_diagCLM_le _ _ _ (by norm_num)

theorem norm_roundedDelta_le (s : ℤ) : ‖roundedDelta s‖ ≤ 2 :=
  norm_diagCLM_le _ _ _ (by norm_num)

theorem exactDelta_eq_delta (s : ℤ) (f : Family) :
    exactDelta s f = delta (s:ℝ) f := by
  apply ext_toRealSeq
  funext p
  unfold exactDelta delta timeShift
  rw [toRealSeq_diagCLM, toRealSeq_sub, Pi.sub_apply,toRealSeq_diagCLM]
  unfold exactSymbol
  ring

theorem norm_delta_diff_le (s : ℤ) : ‖exactDelta s-roundedDelta s‖ ≤ delayError := by
  let D : Family →L[ℂ] Family :=
    diagCLM (fun p => exactSymbol s p.1-roundedSymbol s p.1) delayError (fun p => roundSymbol_error s p.1)
  have h : exactDelta s-roundedDelta s = D := by
    ext f
    apply ext_toRealSeq
    funext p
    change toRealSeq (exactDelta s f-roundedDelta s f) p = toRealSeq (D f) p
    unfold exactDelta roundedDelta D
    rw [toRealSeq_sub,Pi.sub_apply,toRealSeq_diagCLM,toRealSeq_diagCLM,toRealSeq_diagCLM]
    ring
  rw [h]
  exact norm_diagCLM_le _ _ _ delayError_nonneg

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
