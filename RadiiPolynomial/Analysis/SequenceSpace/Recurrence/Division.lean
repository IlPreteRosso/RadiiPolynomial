import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Division after subtracting the value at zero

The columns solve the coordinate recurrence backwards. An alternating functional
with signs +, +, −, − attains each column estimate in absolute value.
This argument works with weights for which multiplication has no bounded extension.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis

section Columns
variable {w : ℕ → ℝ} [PosWeight w] (c : ℕ → ℝ)

private def divisionColumn (w : ℕ → ℝ) [PosWeight w] : ℕ → Space w
  | 0 => 0
  | 1 => (1-c 0)⁻¹ • atom w 0
  | n+2 => (1-c (n+1))⁻¹ • (atom w (n+1) - c (n+1) • divisionColumn w n)

private theorem divisionColumn_succ (n : ℕ) :
    divisionColumn c w (n+1) =
      (1-c n)⁻¹ • (atom w n - c n • divisionColumn c w (n-1)) := by
  cases n with
  | zero => simp [divisionColumn]
  | succ k => rw [divisionColumn.eq_3, Nat.add_sub_cancel]

end Columns

variable (c : ℕ → ℝ)

/-- For 0 ≤ cₙ < 1 this is the exact division cost on the n-th atom.
The recursively subtracted column has smaller degree than the new term. -/
def divisionCost (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => w 0 / (1-c 0)
  | n+2 => (w (n+1) + c (n+1) * divisionCost w n) / (1-c (n+1))

theorem divisionCost_zero : divisionCost c w 0 = 0 := divisionCost.eq_1 c w

theorem divisionCost_succ (n : ℕ) :
    divisionCost c w (n+1) = (w n + c n * divisionCost c w (n-1)) / (1-c n) := by
  cases n with
  | zero => simp [divisionCost]
  | succ k => rw [divisionCost.eq_3, Nat.add_sub_cancel]

private def signPair : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => -signPair n

private theorem signPair_norm (n : ℕ) : ‖signPair n‖ = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [signPair, norm_one]
    | 1 => rw [signPair, norm_one]
    | k+2 => rw [signPair, norm_neg, ih k (by omega)]

variable {w : ℕ → ℝ} [PosWeight w]

private theorem signed_price (n : ℕ) : ‖signPair n * w n‖ ≤ 1 * w n := by
  have hw : 0 ≤ w n := by rw [← norm_atom (w := w) n]; exact norm_nonneg _
  rw [norm_mul, signPair_norm, Real.norm_of_nonneg hw]

variable (hp : ∀ n, 0 ≤ c n) (hl : ∀ n, c n < 1)

include hp hl in
private theorem norm_divisionColumn_le_cost (n : ℕ) : ‖divisionColumn c w n‖ ≤ divisionCost c w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [divisionColumn, norm_zero, divisionCost_zero]
    | succ k =>
      have hpos := sub_pos.mpr (hl k)
      rw [divisionColumn_succ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        divisionCost_succ, div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_atom, norm_smul, Real.norm_of_nonneg (hp k)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (k-1) (by omega)) (hp k))

include hl in
private theorem signed_columns (Q : Space w →L[ℝ] Space w) (q0 : Q (atom w 0) = 0)
    (qs : ∀ n, Q (generatorColumn c w n) = atom w n) (n : ℕ) :
    ofColumns (signed_price (w := w)) (Q (atom w n)) = signPair (n-1) * divisionCost c w n := by
  let φ := ofColumns (signed_price (w := w))
  change φ (Q (atom w n)) = _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [q0, map_zero, divisionCost_zero, mul_zero]
    | succ k =>
      have eq := congrArg φ (qs k)
      unfold generatorColumn at eq
      have hf : φ (atom w k) = signPair k * w k := ofColumns_atom _ _
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hf,
        smul_eq_mul, smul_eq_mul, ih (k-1) (by omega)] at eq
      have neg : c k * (signPair (k-1-1) * divisionCost c w (k-1)) =
          -(signPair k * (c k * divisionCost c w (k-1))) := by
        match k with
        | 0 => simp [divisionCost_zero]
        | 1 => simp [divisionCost_zero]
        | j+2 => rw [signPair.eq_3, show j+2-1-1 = j by omega]; ring
      rw [neg, ← sub_eq_add_neg] at eq
      rw [Nat.add_sub_cancel, divisionCost_succ, ← mul_div_assoc]
      apply (eq_div_iff (sub_pos.mpr (hl k)).ne').mpr
      rw [mul_comm _ (1-c k), mul_add]
      exact sub_eq_iff_eq_add.mp eq

include hp hl in
/-- Every bounded quotient with the prescribed action has these exact column norms. -/
theorem norm_division_atom (Q : Space w →L[ℝ] Space w) (q0 : Q (atom w 0) = 0)
    (qs : ∀ n, Q (generatorColumn c w n) = atom w n) (n : ℕ) :
    ‖Q (atom w n)‖ = divisionCost c w n := by
  have col (j) : Q (atom w j) = divisionColumn c w j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => rwa [divisionColumn]
      | succ k =>
        have eq := qs k
        rw [generatorColumn, map_add, map_smul, map_smul, ih (k-1) (by omega)] at eq
        rw [divisionColumn_succ, ← eq_sub_of_add_eq eq, inv_smul_smul₀ (sub_pos.mpr (hl k)).ne']
  apply le_antisymm
  · rw [col]
    exact norm_divisionColumn_le_cost c hp hl n
  have h := norm_ofColumns_le (signed_price (w := w)) zero_le_one
  have a := (ofColumns (signed_price (w := w))).le_of_opNorm_le h (Q (atom w n))
  rw [signed_columns c hl Q q0 qs, norm_mul, signPair_norm, one_mul, one_mul] at a
  exact (le_abs_self _).trans a

include hp hl in
/-- Exact weighted criterion for a bounded operator Q with Q 1 = 0 and Q(x f) = f.
It only uses the coordinate columns. No bounded multiplication is assumed. -/
theorem exists_division_iff (K : ℝ) (hk : 0 ≤ K) :
    (∃ Q : Space w →L[ℝ] Space w, Q (atom w 0) = 0 ∧
      (∀ n, Q (generatorColumn c w n) = atom w n) ∧
      ‖Q‖ ≤ K) ↔ ∀ n, divisionCost c w n ≤ K * w n := by
  constructor
  · rintro ⟨Q, q0, qs, hQ⟩ n
    rw [← norm_division_atom c hp hl Q q0 qs]
    exact (norm_le_iff Q hk).mp hQ n
  intro hq
  have h : ∀ n, ‖divisionColumn c w n‖ ≤ K * w n :=
    fun n => (norm_divisionColumn_le_cost c hp hl n).trans (hq n)
  refine ⟨ofColumns h, by rw [ofColumns_atom, divisionColumn], ?_, norm_ofColumns_le h hk⟩
  intro n
  rw [generatorColumn, map_add, map_smul, map_smul, ofColumns_atom, ofColumns_atom, divisionColumn_succ,
    smul_inv_smul₀ (sub_pos.mpr (hl n)).ne', sub_add_cancel]

end RadiiPolynomial.Recurrence
