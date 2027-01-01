import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Basic
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Evaluation
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# The polynomial basis of a symmetric recurrence

The forward pivots alone force the degrees. Normalization at row zero
makes the coordinate act by the prescribed tridiagonal matrix.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open Polynomial

variable (c : ℕ → ℝ)

/-- Polynomial counterpart of the scalar recurrence `mode`. -/
def poly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => (1 - c (n+1))⁻¹ • (X * poly (n+1) - c (n+1) • poly n)

/-- Scalar realization of each polynomial, before any completion. -/
theorem eval_poly (t : ℝ) (n : ℕ) : (poly c n).eval t = mode c t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [poly, mode]
  | one => simp [poly, mode]
  | more n ih ih' =>
    simp only [poly, eval_smul, eval_sub, eval_mul, eval_X, ih, ih', mode, smul_eq_mul,
      div_eq_inv_mul]

variable (hc : ∀ n, 1 - c n ≠ 0)

include hc in
/-- At each step the coordinate raises the degree above the lower correction. -/
theorem degree_poly (n : ℕ) : (poly c n).degree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => simp [poly]
  | more n ih ih' =>
    rw [poly, smul_eq_C_mul, degree_C_mul (inv_ne_zero (hc _)),
      degree_sub_eq_left_of_degree_lt, degree_mul, degree_X, ih', add_comm]
    · rw [← Nat.cast_one (R := WithBot ℕ), ← Nat.cast_add]
    · apply lt_of_le_of_lt (degree_smul_le _ _)
      rw [ih, degree_mul, degree_X, ih', add_comm]
      rw [← Nat.cast_one (R := WithBot ℕ), ← Nat.cast_add, Nat.cast_lt]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)

/-- The finite coefficient model determined by the recurrence. -/
def polyBasis : Module.Basis ℕ ℝ ℝ[X] :=
  let S : Polynomial.Sequence ℝ := ⟨poly c, degree_poly c hc⟩
  S.basis fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))

/-- The basis vectors have the explicit recursive formula. -/
theorem polyBasis_apply (n : ℕ) : polyBasis c hc n = poly c n := by
  unfold polyBasis
  rw [Sequence.basis_eq_self]

@[simp] theorem polyBasis_zero : polyBasis c hc 0 = 1 := by
  rw [polyBasis_apply, poly]

@[simp] theorem polyBasis_one : polyBasis c hc 1 = X := by
  rw [polyBasis_apply, poly]

/-- Multiplication by the coordinate requires only the two adjacent rows. -/
theorem polyBasis_step (h0 : c 0 = 0) (n : ℕ) :
    (1 - c n) • polyBasis c hc (n+1) + c n • polyBasis c hc (n-1) = X * polyBasis c hc n := by
  cases n with
  | zero => simp [h0]
  | succ n =>
    simp only [polyBasis_apply, Nat.succ_sub_one]
    rw [poly, smul_inv_smul₀ (hc _), sub_add_cancel]

end RadiiPolynomial.Recurrence
