import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteBounds
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Pinned

/-! Independent exact bounds for the decoded dyadic inverse matrices. -/

noncomputable section
open scoped Matrix

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def ratModeMassSq (i : ℕ) : ℚ := if i = 0 then 1 else 2

def frobeniusSqExact (a : Array Int) (n : ℕ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n,
    ratModeMassSq i.val * (WhithamCompact.matrix a n n i j)^2 / ratModeMassSq j.val

theorem modeMass_sq (i : ℕ) : (modeMass i)^2 = (ratModeMassSq i : ℝ) := by
  unfold modeMass ratModeMassSq
  split_ifs <;> norm_num [Real.sq_sqrt]

theorem frobeniusSqExact_eq (a : Array Int) (n : ℕ) :
    (frobeniusSqExact a n : ℝ) = frobeniusSq (normalizedMatrix (WhithamCompact.matrix a n n)) := by
  unfold frobeniusSqExact frobeniusSq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = (modeMass i.val * (WhithamCompact.matrix a n n i j : ℝ) / modeMass j.val)^2
  rw [div_pow, mul_pow, modeMass_sq, modeMass_sq]

set_option maxRecDepth 12000 in
theorem gravity_matrix_frob_sq : frobeniusSqExact WhithamCompact.gravityNums 801 ≤ 30^2 := by
  native_decide

set_option maxRecDepth 12000 in
theorem capillary_matrix_frob_sq : frobeniusSqExact WhithamCompact.capillaryNums 501 ≤ 24^2 := by
  native_decide

theorem gravity_matrix_bound : ‖matrixCLM (normalizedMatrix gravityMatrix)‖ ≤ 30 := by
  apply (matrixCLM_norm_le_frobenius _).trans
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 30), gravityMatrix, ← frobeniusSqExact_eq]
  exact_mod_cast gravity_matrix_frob_sq

theorem capillary_matrix_bound : ‖matrixCLM (normalizedMatrix capillaryMatrix)‖ ≤ 24 := by
  apply (matrixCLM_norm_le_frobenius _).trans
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 24), capillaryMatrix, ← frobeniusSqExact_eq]
  exact_mod_cast capillary_matrix_frob_sq

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
