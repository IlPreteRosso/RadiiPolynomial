import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Algebra

/-!
# A signed product with two different norm bounds

The exceptional row gives P₁² = 2P₂ − P₀. At unit weight this costs three.
Charging twice for degree one allows a contractive product even though
the weight drops immediately after that degree.
-/

noncomputable section
namespace RadiiPolynomial.Tests.SignedRecurrence

open RadiiPolynomial.Recurrence RadiiPolynomial.Recurrence.Linearization

/-- The sole nonzero backward entry is negative. -/
def row (n : ℕ) : ℝ := if n = 1 then -1 else 0

private theorem forward (n : ℕ) : 1 - row n ≠ 0 := by
  unfold row
  split <;> norm_num

private theorem symmetry (i j k : ℕ) : coeff row i j k = coeff row j i k :=
  mirror_symm row (delta k) i j

/-- The exceptional column, including its negative constant term. -/
theorem square (k : ℕ) :
    coeff row 1 1 k = 2 * delta k 2 - delta k 0 := by
  have h := coeff_step row forward 0 1 k
  simp only [row, ite_true, ite_false, Nat.zero_ne_one, coeff_zero, delta] at h ⊢
  linarith

private theorem shift (j k : ℕ) : coeff row 1 (j+2) k = delta k (j+3) := by
  have h := coeff_step row forward 0 (j+2) k
  simpa [row, coeff_zero, delta, Nat.add_assoc] using h

/-- Away from the exceptional rows the column splits into two equal masses. -/
theorem bulk (i j k : ℕ) :
    coeff row (i+2) (j+2) k = (delta k (i+j+4) + delta k (i+j+2)) / 2 := by
  induction i generalizing j with
  | zero =>
    have h := coeff_step row forward 1 (j+2) k
    rw [shift (j+1) k, coeff_zero] at h
    simp only [row, delta, ite_true, ite_false, show j+2 ≠ 1 by omega, Nat.zero_add,
      Nat.add_assoc] at h ⊢
    linarith
  | succ i ih =>
    have h := coeff_step row forward (i+2) (j+2) k
    simp [row] at h
    rw [h, ih (j+1), show i.succ + j = i + (j+1) by omega]

/-- A negative entry prevents contractivity at unit weight. -/
theorem no_contract : ¬ Nonempty (Model row unitWeight) := by
  intro h
  have hn := (Model.unit_iff_nonnegative row (by simp [row]) forward).mp h 1 1 0
  norm_num [square, delta] at hn

/-- Absolute cost of a column of the signed recurrence. -/
def cost (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑' k, |coeff row i j k| * w k

private theorem exceptional_cost (w : ℕ → ℝ) : cost w 1 1 = 2 * w 2 + w 0 := by
  have H := (hasSum_ite_eq 2 (2 * w 2)).add (hasSum_ite_eq 0 (w 0))
  apply HasSum.tsum_eq
  refine H.congr_fun ?_
  intro k
  by_cases h : k = 2
  · subst k
    norm_num [square, delta]
  by_cases h' : k = 0
  · subst k
    norm_num [square, delta]
  simp [square, delta, h, h']

/-- The bound three at unit weight is attained by the exceptional column. -/
theorem sharp_cost : cost unitWeight 1 1 = 3 := by
  rw [exceptional_cost]
  norm_num [unitWeight]

private theorem prices (w : ℕ → ℝ) (C : ℝ) (h0 : w 0 = 1) (h1 : 1 ≤ w 1)
    (ht : ∀ n, w (n+2) = 1) (hC : 1 ≤ C) (hs : 3 ≤ C * w 1 * w 1) :
    ColumnBound row w C := by
  have lower (i : ℕ) : 1 ≤ w i := by
    match i with
    | 0 => exact h0.ge
    | 1 => exact h1
    | n+2 => exact (ht n).ge
  have unit (j : ℕ) : cost w 0 j = w j := by
    apply HasSum.tsum_eq
    refine (hasSum_ite_eq j (w j)).congr_fun ?_
    intro k
    by_cases h : k = j <;> simp [coeff_zero, h]
  have step (j : ℕ) : cost w 1 (j+2) = 1 := by
    apply HasSum.tsum_eq
    refine (hasSum_ite_eq (j+3) (1 : ℝ)).congr_fun ?_
    intro k
    by_cases h : k = j+3 <;> simp [shift, delta, h, ht (j+1)]
  have pair (i j : ℕ) : cost w (i+2) (j+2) = 1 := by
    have H := (hasSum_ite_eq (i+j+4) (1/2 : ℝ)).add (hasSum_ite_eq (i+j+2) (1/2 : ℝ))
    rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num]
    apply HasSum.tsum_eq
    refine H.congr_fun ?_
    intro k
    by_cases h : k = i+j+4
    · subst k
      norm_num [bulk, delta, ht (i+j+2), show i+j+4 ≠ i+j+2 by omega]
    by_cases h' : k = i+j+2
    · subst k
      norm_num [bulk, delta, ht (i+j), show i+j+2 ≠ i+j+4 by omega]
    simp [bulk, delta, h, h']
  have swap (i j : ℕ) : cost w i j = cost w j i := by
    unfold cost
    simp_rw [symmetry i j]
  intro i j
  change cost w i j ≤ _
  have base := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (lower i))
    (lower j)
  match i, j with
  | 0, j =>
    rw [unit, h0, mul_one]
    exact le_mul_of_one_le_left (zero_le_one.trans (lower j)) hC
  | i+1, 0 =>
    rw [swap, unit, h0, mul_one]
    exact le_mul_of_one_le_left (zero_le_one.trans (lower _)) hC
  | 1, 1 =>
    rw [exceptional_cost, ht 0, h0]
    linarith
  | 1, j+2 => rwa [step]
  | i+2, 1 => rwa [swap, step]
  | i+2, j+2 => rwa [pair]

/-- All unit-weight columns cost at most three. -/
theorem unit_bound : ColumnBound row unitWeight 3 :=
  prices _ _ rfl le_rfl (fun _ => rfl) (by norm_num) (by norm_num [unitWeight])

/-- Unit weight admits a bounded realization with cost three. -/
theorem unit_product :
    ∃! B : WeightedBasis.Space (unitWeight (M := ℕ)) →L[ℝ]
        WeightedBasis.Space (unitWeight (M := ℕ)) →L[ℝ] WeightedBasis.Space (unitWeight (M := ℕ)),
      IsProduct row B ∧ (∀ x y, B x y = B y x) ∧ ‖B‖ ≤ 3 :=
  (product_bound_iff (by simp [row]) forward).mpr unit_bound

/-- Only the generator is charged twice. -/
def weight (n : ℕ) : ℝ := if n = 1 then 2 else 1

instance : PosWeight weight where
  weight_pos n := by unfold weight; split <;> norm_num

/-- This weight lies outside the monotone sufficient test. -/
theorem weight_drop : ¬ Monotone weight := by
  intro h
  have h12 := h (show 1 ≤ (2 : ℕ) by decide)
  norm_num [weight] at h12

/-- The absolute column test handles both the negative sign and the drop. -/
theorem weighted_bound : ColumnBound row weight 1 :=
  prices _ _ rfl (by norm_num [weight]) (by intro n; simp [weight]) le_rfl (by norm_num [weight])

/-- Contractive multiplication with the given signed recurrence. -/
def signedModel : Model row weight :=
  Model.ofColumnBound row (by simp [row]) forward weighted_bound

end RadiiPolynomial.Tests.SignedRecurrence
