import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Construction
import RadiiPolynomial.Examples.tests.AlternatingRecurrence
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Dual
import Mathlib.Tactic.IntervalCases

/-!
# Three tests of contractivity at unit weight

One row has a drop, two geometric phases exceed one half, and a final
row stays at or below one half but forces a negative coefficient.
-/

noncomputable section
namespace RadiiPolynomial.Tests.RecurrenceColumns

open RadiiPolynomial.Recurrence WeightedBasis lpOneAlg

/-- Generalized Chebyshev modes for |x| dx. See Kahler, arXiv:1812.05542, (3.1)–(3.2). -/
def row (i : ℕ) : ℝ := if i % 2 = 0 then ultraspherical 1 (i / 2) else 1/2

private theorem row_zero : row 0 = 0 := ultraspherical_zero 1

private theorem row_half (i : ℕ) : row i ≤ 1/2 := by
  unfold row
  split
  · exact ultraspherical_le_half zero_le_one _
  · exact le_rfl

private theorem row_step (i : ℕ) : row i ≤ row (i+2) := by
  simp only [row, Nat.add_mod_right]
  split
  · exact ultraspherical_monotone zero_le_one (by omega)
  · exact le_rfl

/-- The drop from one half to one third rules out the monotone test. -/
theorem row_not_monotone : ¬ Monotone row := by
  intro h
  have h12 := h (show 1 ≤ (2 : ℕ) by decide)
  norm_num [row, ultraspherical] at h12

/-- The two subsequences suffice for contractivity in coefficient mass. -/
def parityModel : Model row unitWeight :=
  Model.ofParity row row_zero (by
    intro i
    unfold row ultraspherical
    split <;> positivity) row_half row_step monotone_const (by simp [unitWeight])

/-- The actual product of two degree-two atoms has no degree-two component. -/
theorem square_two :
    parityModel.mul (atom unitWeight 2) (atom unitWeight 2) =
      (1/3 : ℝ) • atom unitWeight 0 + (2/3 : ℝ) • atom unitWeight 4 := by
  have hc (i : ℕ) : 1 - row i ≠ 0 := by linarith [row_half i]
  refine ext_toRealSeq (funext fun k => ?_)
  rw [parityModel.isProduct.coeff_atom row_zero hc]
  simp only [toRealSeq_add, toRealSeq_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, atom, toRealSeq_single]
  by_cases hk : k ≤ 4
  · interval_cases k <;>
      norm_num [Linearization.coeff, Linearization.mirror, Linearization.extend,
        Linearization.delta, row, ultraspherical]
  · rw [(Linearization.coeff_mass_support row hc 2 2).2 k (by omega)]
    simp [show k ≠ 0 by omega, show k ≠ 4 by omega]

/-- The comparison constructor works for either choice of large parity. -/
def comparisonModel (p : ℕ) : Model (Alternating.phase p) unitWeight :=
  Model.ofComparison _ (Alternating.phase_zero p)
    (fun i => (Alternating.phase_mem p (Nat.succ_pos i)).1)
    (Alternating.lt_one p) (Alternating.admits p) monotone_const (by simp [unitWeight])

/-- The even phase exceeds one half at its first positive even index. -/
theorem even_above_half : 1/2 < Alternating.phase 0 2 := by
  change (1/2 : ℝ) < 1 - (1/5 : ℝ)^2
  norm_num

/-- The odd phase exceeds one half at its first index. -/
theorem odd_above_half : 1/2 < Alternating.phase 1 1 := by
  change (1/2 : ℝ) < 1 - (1/5 : ℝ)^1
  norm_num

/-- A downward step followed by a constant tail. -/
def bad (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 1/2 else 1/8

/-- The failure is already visible in one finite column. -/
theorem negative_column : Linearization.coeff bad 2 2 2 = -21/32 := by
  norm_num [Linearization.coeff, Linearization.mirror, Linearization.extend,
    Linearization.delta, bad]

/-- No contractive product at unit weight can realize this generator row. -/
theorem no_unit_model : ¬ Nonempty (Model bad unitWeight) := by
  have hc (i : ℕ) : 1 - bad i ≠ 0 := by
    unfold bad
    split_ifs <;> norm_num
  intro h
  have hsign := (Model.unit_iff_nonnegative bad (by simp [bad]) hc).mp h 2 2 2
  rw [negative_column] at hsign
  norm_num at hsign

/-- The same negative column obstructs triangular witnesses. -/
theorem no_witnesses : ¬ Linearization.Dual.Witnesses bad := by
  have hc (i : ℕ) : 1 - bad i ≠ 0 := by
    unfold bad
    split_ifs <;> norm_num
  exact fun h => no_unit_model ((Linearization.Dual.unit_iff_witnesses bad (by simp [bad]) hc).mpr h)

end RadiiPolynomial.Tests.RecurrenceColumns
