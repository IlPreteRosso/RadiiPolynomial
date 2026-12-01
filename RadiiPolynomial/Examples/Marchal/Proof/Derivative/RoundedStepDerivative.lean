import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PhaseVariation

/-! The centre derivative and its dyadic-phase approximation differ by
less than the reserved phase budget. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
set_option exponentiation.threshold 1024

private theorem phase_list_error (x : Ambient) (l : List Word) :
    ‖((l.map (wordDerivative exactDelta regeneratedAmbient)).sum) x -
      ((l.map (wordDerivative roundedDelta regeneratedAmbient)).sum) x‖ ≤
        ((l.map phaseWordBudget).sum:ℝ)*delayError*‖x‖ := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons,add_apply,Rat.cast_add]
    have hdiff : ∀ a b c d : Family, (a+b)-(c+d)=(a-c)+(b-d) := by intros; abel
    rw [hdiff]
    exact ((norm_add_le _ _).trans (add_le_add (phaseWord_error _ _) ih)).trans_eq (by ring)

theorem phase_row_error (x : Ambient) (j : Fin 10) :
    ‖lowerWordsDerivative exactDelta regeneratedAmbient j x -
      lowerWordsDerivative roundedDelta regeneratedAmbient j x‖ ≤
        (phaseRowBudget j:ℝ)*delayError*‖x‖ :=
  phase_list_error x (residualWords j)

def roundedRawDerivative : Ambient →L[ℂ] Ambient :=
  gatherRows (fun j => truncationCLM j+lowerWordsDerivative roundedDelta regeneratedAmbient j)

def roundedStepDerivative : Ambient →L[ℂ] Ambient :=
  highCLM+sourceReturn.comp roundedRawDerivative

def roundedDefect : Ambient →L[ℂ] Ambient :=
  ContinuousLinearMap.id ℂ Ambient-roundedStepDerivative

theorem phaseRawError :
    ‖rawDerivative regeneratedAmbient-roundedRawDerivative‖ ≤
      (totalPhaseBudget:ℝ)*delayError := by
  have hn0 : 0≤totalPhaseBudget := by native_decide
  have hn : (0:ℝ)≤(totalPhaseBudget:ℝ) := by exact_mod_cast hn0
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hn delayError_nonneg)
  intro x
  rw [sub_apply,sumNorm]
  have h (j : Fin 10) :
      (rawDerivative regeneratedAmbient x-roundedRawDerivative x) j =
        lowerWordsDerivative exactDelta regeneratedAmbient j x -
          lowerWordsDerivative roundedDelta regeneratedAmbient j x := by
    change rawDerivative regeneratedAmbient x j - roundedRawDerivative x j = _
    simp only [rawDerivative,roundedRawDerivative,gatherRows_apply,add_apply]
    abel
  simp only [h]
  refine (Finset.sum_le_sum fun j _ => phase_row_error x j).trans ?_
  rw [←Finset.sum_mul,←Finset.sum_mul,←Rat.cast_sum]
  rfl

theorem phaseStepError :
    ‖stepDerivative regeneratedAmbient-roundedStepDerivative‖ ≤ 1/10^12 := by
  have h : stepDerivative regeneratedAmbient-roundedStepDerivative =
      sourceReturn.comp (rawDerivative regeneratedAmbient-roundedRawDerivative) := by
    ext x
    simp [stepDerivative,roundedStepDerivative]
  rw [h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul norm_sourceReturn_le phaseRawError (norm_nonneg _) (by norm_num)).trans ?_)
  have hq : (((30:ℚ)*totalPhaseBudget/(2*(2:ℚ)^80):ℚ):ℝ) ≤ ((1/10^12:ℚ):ℝ) :=
    Rat.cast_le.mpr totalPhase_small
  push_cast at hq
  simpa only [delayError,RadiiPolynomial.Examples.Marchal.Internal.Residual.scaleNat,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_assoc,one_mul] using hq

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
