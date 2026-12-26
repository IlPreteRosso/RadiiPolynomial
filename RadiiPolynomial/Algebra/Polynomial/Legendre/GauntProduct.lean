import RadiiPolynomial.Algebra.Polynomial.Legendre.Basic
import RadiiPolynomial.Algebra.Polynomial.Legendre.GauntCoefficients
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Exact product law for normalized Legendre atoms

The Bonnet recurrence determines the rational polynomial represented by each
row of the Gaunt table. Evaluation at one gives the total row mass.
-/

namespace RadiiPolynomial.Legendre
open Polynomial
open scoped BigOperators
noncomputable section

private def atomPolynomial (n : ℕ) : ℚ[X] := evalRecurrence X n

private theorem atomPolynomial_aeval {A : Type*} [CommRing A] [Algebra ℚ A]
    (s : A) (n : ℕ) : aeval s (atomPolynomial n) = evalRecurrence s n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [atomPolynomial, evalRecurrence]
  | one => simp [atomPolynomial, evalRecurrence]
  | more n ih₀ ih₁ =>
    simp only [atomPolynomial] at ih₀ ih₁ ⊢
    rw [evalRecurrence, evalRecurrence]
    simp only [map_smul, map_sub, map_mul, aeval_X, ih₀, ih₁]

private abbrev P := atomPolynomial

/-- Bonnet's recurrence, including the zero row. -/
private theorem bonnet (m : ℕ) :
    (m+1 : ℚ) • P (m+1) =
      (2*m+1 : ℚ) • (X * P m) - (m : ℚ) • P (m-1) := by
  cases m with
  | zero => simp [P, atomPolynomial, evalRecurrence]
  | succ n =>
    simp only [Nat.cast_succ, Nat.succ_sub_one]
    change (n + 1 + 1 : ℚ) •
          (((n+2 : ℚ)⁻¹) • ((2*(n+1)+1 : ℚ) • (X * P (n+1)) -
            (n+1 : ℚ) • P n)) =
        (2*(n+1)+1 : ℚ) • (X * P (n+1)) - (n+1 : ℚ) • P n
    rw [smul_smul]
    have h : (n+1+1 : ℚ) * (n+2 : ℚ)⁻¹ = 1 := by
      rw [show (n+1+1 : ℚ) = n+2 by ring]
      exact mul_inv_cancel₀ (by positivity)
    rw [h, one_smul]

private theorem weighted_shift_formula (u : ℚ) (k : ℕ) :
    X * (((2*k+1 : ℚ) * u) • P k) =
      ((k+1 : ℚ) * u) • P (k+1) + ((k : ℚ) * u) • P (k-1) := by
  have e := congrArg (fun x : ℚ[X] => u • x) (bonnet k)
  simp only [smul_sub, smul_smul] at e
  rw [mul_smul_comm]
  rw [mul_comm (2*(k:ℚ)+1) u]
  simpa only [mul_comm u] using eq_add_of_sub_eq e.symm

private theorem upward (B : ℕ) (u : ℕ → ℚ) :
    (∑ k ∈ Finset.range B, ((k+1 : ℚ) * u k) • P (k+1)) =
      ∑ k ∈ Finset.range (B+1), ((k : ℚ) * u (k-1)) • P k := by
  rw [Finset.sum_range_succ']
  simp

private theorem downward (B : ℕ) (u : ℕ → ℚ)
    (hz : ∀ k, B < k → u k = 0) :
    (∑ k ∈ Finset.range (B+1), ((k : ℚ) * u k) • P (k-1)) =
      ∑ k ∈ Finset.range (B+2), ((k+1 : ℚ) * u (k+1)) • P k := by
  rw [Finset.sum_range_succ']
  rw [show B + 2 = B + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  simp [hz _ (by omega : B < B + 1), hz _ (by omega : B < B + 1 + 1)]

private def rowPolynomial (n : ℕ) (g : ℕ → ℕ → ℚ) (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m+n+1), g m k • P k

private theorem multiply_row (n : ℕ) (g u : ℕ → ℕ → ℚ) (m : ℕ)
    (hcast : ∀ j k, g j k = (2*k+1 : ℚ) * u j k)
    (hzero : ∀ j k, j+n < k → u j k = 0) :
    X * rowPolynomial n g m =
      ∑ k ∈ Finset.range (m+n+2),
        ((k : ℚ) * u m (k-1) + (k+1 : ℚ) * u m (k+1)) • P k := by
  simp only [rowPolynomial, Finset.mul_sum, hcast, weighted_shift_formula,
    Finset.sum_add_distrib, add_smul]
  rw [upward, downward _ _ (hzero m)]

private theorem row_extend (n : ℕ) (g u : ℕ → ℕ → ℚ) (m B : ℕ)
    (hcast : ∀ j k, g j k = (2*k+1 : ℚ) * u j k)
    (hzero : ∀ j k, j+n < k → u j k = 0) (hB : m+n+1 ≤ B) :
    rowPolynomial n g m = ∑ k ∈ Finset.range B, g m k • P k := by
  unfold rowPolynomial
  refine Finset.sum_subset (Finset.range_subset_range.mpr hB) fun k _ hk => ?_
  rw [hcast, hzero _ _ (by simpa [Finset.mem_range] using hk), mul_zero, zero_smul]

private theorem reconstructed_step (n : ℕ) (g u : ℕ → ℕ → ℚ)
    (hcast : ∀ m k, g m k = (2*k+1 : ℚ) * u m k)
    (hzero : ∀ m k, m+n < k → u m k = 0)
    (hrec : ∀ (m k : ℕ), (m+1 : ℚ)*g (m+1) k =
      (2*m+1 : ℚ)*((k : ℚ)*u m (k-1)+(k+1 : ℚ)*u m (k+1)) - (m : ℚ)*g (m-1) k)
    (m : ℕ) :
    (m+1 : ℚ) • rowPolynomial n g (m+1) =
      (2*m+1 : ℚ) • (X * rowPolynomial n g m) - (m : ℚ) • rowPolynomial n g (m-1) := by
  rw [multiply_row n g u m hcast hzero, row_extend n g u (m-1) (m+n+2) hcast hzero (by omega)]
  unfold rowPolynomial
  rw [show m+1+n+1 = m+n+2 by omega]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul, hrec]

/-- The rational row recurrence determines the actual Legendre product table. -/
private theorem polynomial_reconstruction (n : ℕ) (g u : ℕ → ℕ → ℚ)
    (hcast : ∀ m k, g m k = (2*k+1 : ℚ) * u m k)
    (hzero : ∀ m k, m+n < k → u m k = 0)
    (hbase : ∀ k, g 0 k = if k=n then 1 else 0)
    (hrec : ∀ (m k : ℕ), (m+1 : ℚ)*g (m+1) k =
      (2*m+1 : ℚ)*((k : ℚ)*u m (k-1)+(k+1 : ℚ)*u m (k+1)) - (m : ℚ)*g (m-1) k)
    (m : ℕ) :
    (∑ k ∈ Finset.range (m+n+1), g m k • P k) = P m * P n := by
  change rowPolynomial n g m = P m * P n
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp [rowPolynomial, hbase, Finset.mem_range, P, atomPolynomial,
        evalRecurrence]
    | succ m =>
      have hQ := reconstructed_step n g u hcast hzero hrec m
      have hP := congrArg (fun z : ℚ[X] => z * P n) (bonnet m)
      simp only [sub_mul, smul_mul_assoc, mul_assoc] at hP
      rw [ih m (by omega), ih (m-1) (by omega)] at hQ
      exact smul_right_injective (M := ℚ[X]) (show (m + 1 : ℚ) ≠ 0 by positivity)
        (hQ.trans hP.symm)

private theorem atomPolynomial_eval_one (j : ℕ) : (P j).eval 1 = 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [P, atomPolynomial, evalRecurrence]
    | succ j =>
      have e := congrArg (fun q : ℚ[X] => q.eval 1) (bonnet j)
      simp only [eval_smul, eval_mul, eval_X, eval_sub, ih j (by omega),
        ih (j-1) (by omega), smul_eq_mul, mul_one] at e
      have hc : (j + 1 : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hc
      linear_combination e

private theorem gaunt_polynomial (m n : ℕ) :
    (∑ k ∈ Finset.range (m+n+1), gaunt m n k • atomPolynomial k) =
      atomPolynomial m * atomPolynomial n :=
  polynomial_reconstruction n (fun m k => gaunt m n k) (fun m k => GauntData.kernel m n k)
    (fun _ _ => rfl)
    (fun _ _ h => GauntData.kernel_of_gt (by exact_mod_cast h)) (gaunt_zero_left n)
    (fun m k => GauntData.coeff_recur m n k) m

/-- Every Gaunt product row has unit mass in the normalized atoms. -/
theorem gaunt_mass (m n : ℕ) : ∑ k ∈ Finset.range (m+n+1), gaunt m n k = 1 := by
  have h := congrArg (fun q : ℚ[X] => q.eval 1) (gaunt_polynomial m n)
  simpa only [eval_finsetSum, eval_smul, eval_mul, atomPolynomial_eval_one, smul_eq_mul,
    mul_one] using h

/-- Evaluating the Gaunt row gives the product of the two normalized Legendre values. -/
theorem gaunt_product_eval (s : ℝ) (m n : ℕ) :
    (∑ k ∈ Finset.range (m+n+1), (gaunt m n k : ℝ) * evalRecurrence s k) =
      evalRecurrence s m * evalRecurrence s n := by
  have h := congrArg (aeval s : ℚ[X] →ₐ[ℚ] ℝ) (gaunt_polynomial m n)
  simpa only [map_sum, map_smul, map_mul, atomPolynomial_aeval, Rat.smul_def] using h

end
end RadiiPolynomial.Legendre
