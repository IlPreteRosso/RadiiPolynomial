import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CoarseData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveValidation
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

/-! Independent curvature budgets from exact Frobenius matrix bounds. -/

noncomputable section
open Metric ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

theorem cellOperator_norm_le_of {N : ℕ} {d : ℝ} (hd : 0 < d)
    (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hB : ‖matrixCLM (normalizedMatrix U)‖ ≤ C) (hW : tailBound W ≤ M) :
    ‖cellOperator hd U W‖ ≤ C+M := by
  unfold cellOperator
  apply block_norm_le_of _ hC hM _ _ ?_ ?_
  · intro x
    let R := (cosineBasis hd (N+1)).repr
    change ‖R.symm (matrixCLM (normalizedMatrix U) (R x))‖ ≤ _
    rw [R.symm.norm_map, ← R.norm_map x]
    exact ((matrixCLM (normalizedMatrix U)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  · exact (evenMultiplier_norm_le ..).trans hW

theorem graphPreconditioner_norm_le {N : ℕ} {d : ℝ} (hd : 0 < d)
    (s : ℝ) (hs : |s| = 1) (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ) :
    ‖graphPreconditioner s hd U W‖ ≤ ‖cellOperator hd U W‖ := by
  have h := opNorm_smul_le s (spectralAction (cellOperator hd U W))
  rwa [Real.norm_eq_abs, hs, one_mul, spectralAction_norm] at h

set_option maxRecDepth 12000 in
private theorem gravity_tail_bound_rat : |gravityTail 0| + ratTailMass gravityTail ≤ 2 := by
  native_decide

private theorem gravity_tail_bound_two : tailBound (fun i => (gravityTail i : ℝ)) ≤ 2 := by
  unfold tailBound
  apply max_le (by norm_num)
  rw [← ratTailMass_cast]
  have h := (Rat.cast_le (K := ℝ)).2 gravity_tail_bound_rat
  push_cast at h
  exact h

private theorem capillary_tail_bound_one : tailBound (fun i => (capillaryTail i : ℝ)) ≤ 1 := by
  unfold tailBound
  apply max_le le_rfl
  have hzero (i : Fin 501) :
      (if i = (0 : Fin 501) then (0 : ℝ) else 2*|(capillaryTail i : ℝ)|) = 0 := by
    by_cases hi : i = 0
    · simp [hi]
    · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [capillaryTail, hi, hn]
  rw [tailMass]
  simp only [hzero, Finset.sum_const_zero, add_zero]
  have ht : capillaryTail (0 : Fin 501) = 1 := by rfl
  rw [ht, Rat.cast_one, abs_one]

theorem gravity_preconditioner_norm : ‖gravityPreconditioner‖ ≤ 32 := by
  unfold gravityPreconditioner
  apply (graphPreconditioner_norm_le _ _ (by norm_num) _ _).trans
  simpa only [show (30 : ℝ)+2 = 32 by norm_num] using
    cellOperator_norm_le_of _ _ _ (by norm_num) (by norm_num) gravity_matrix_bound gravity_tail_bound_two

theorem capillary_preconditioner_norm : ‖capillaryPreconditioner‖ ≤ 25 := by
  unfold capillaryPreconditioner
  apply (graphPreconditioner_norm_le _ _ (by norm_num) _ _).trans
  simpa only [show (24 : ℝ)+1 = 25 by norm_num] using
    cellOperator_norm_le_of _ _ _ (by norm_num) (by norm_num) capillary_matrix_bound capillary_tail_bound_one

def gravityCoarseBudget : RadiusBudget :=
  { gravityReplayBudget with derivativeVariation := 19200 }

def capillaryCoarseBudget : RadiusBudget :=
  { capillaryReplayBudget with derivativeVariation := 3750 }

theorem gravity_curvature_budget : 2*‖gravityPreconditioner‖*300 ≤ (gravityCoarseBudget.derivativeVariation : ℝ) := by
  change 2*‖gravityPreconditioner‖*300 ≤ 19200
  linarith [gravity_preconditioner_norm]

theorem capillary_curvature_budget : 2*‖capillaryPreconditioner‖*75 ≤ (capillaryCoarseBudget.derivativeVariation : ℝ) := by
  change 2*‖capillaryPreconditioner‖*75 ≤ 3750
  linarith [capillary_preconditioner_norm]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
