import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
/-! Kronecker substitution in space and time. Evaluate a polynomial in time
with coefficients in spatial polynomials at t = X^W. The width assumption
ensures that two spatial degrees can be added without crossing a time row. -/
namespace RadiiPolynomial.PackedPolynomial.Rectangular
open Polynomial Finset
open scoped Polynomial

variable {R : Type*} [CommSemiring R]

theorem coeff_unwrap {A : (R[X])[X]} {W t k : ℕ}
    (hk : k < W) (hdeg : ∀ i, (A.coeff i).natDegree < W) :
    (A.eval ((X : R[X])^W)).coeff (W*t+k) = (A.coeff t).coeff k := by
  classical
  rw [eval_eq_sum,Polynomial.sum,finsetSum_coeff]
  rw [Finset.sum_eq_single t]
  · rw [← pow_mul,coeff_mul_X_pow']; simp
  · intro i _ h
    rw [← pow_mul,coeff_mul_X_pow']
    rcases lt_or_gt_of_ne h with lo|hi
    · have h1 := Nat.mul_le_mul_left W (Nat.succ_le_of_lt lo)
      rw [Nat.mul_succ] at h1
      have h2 : W*i ≤ W*t+k := by omega
      rw [ite_eq_left h2]
      apply coeff_eq_zero_of_natDegree_lt
      exact (hdeg i).trans_le (by omega)
    · have h1 := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at h1
      rw [ite_eq_right (by omega)]
  · intro h
    have hz := Polynomial.notMem_support_iff.mp h
    simp [hz]

theorem unpack_product {A B : (R[X])[X]} {W a b t k : ℕ}
    (hA : ∀ i, (A.coeff i).natDegree ≤ a) (hB : ∀ j, (B.coeff j).natDegree ≤ b)
    (hw : a+b < W) (hk : k < W) :
    (A.eval ((X:R[X])^W) * B.eval ((X:R[X])^W)).coeff (W*t+k) =
      ∑ ij ∈ Finset.antidiagonal t, ∑ uv ∈ Finset.antidiagonal k,
        (A.coeff ij.1).coeff uv.1 * (B.coeff ij.2).coeff uv.2 := by
  rw [← eval_mul]
  have deg (i : ℕ) : ((A*B).coeff i).natDegree < W := by
    rw [coeff_mul]
    exact (natDegree_sum_le_of_forall_le _ _ fun z _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hA z.1) (hB z.2))).trans_lt hw
  rw [coeff_unwrap hk deg, coeff_mul, finsetSum_coeff]
  simp only [coeff_mul]

/-- A finite rectangle represented as a time polynomial of spatial rows. -/
noncomputable def grid (T S : ℕ) (f : ℕ → ℕ → R) : (R[X])[X] :=
  ∑ i ∈ Finset.range T, monomial i (∑ j ∈ Finset.range S, monomial j (f i j))

theorem grid_coeff (T S i j : ℕ) (f : ℕ → ℕ → R) :
    ((grid T S f).coeff i).coeff j = if i<T ∧ j<S then f i j else 0 := by
  classical
  by_cases hi : i<T <;> by_cases hj : j<S <;> simp [grid,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',hi,hj]

theorem grid_row_degree (T s i : ℕ) (f : ℕ → ℕ → R) :
    ((grid T (s+1) f).coeff i).natDegree ≤ s := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj; simp [grid_coeff,show ¬j<s+1 by omega]

/-- With both zero-extended rectangles in the same flattening, the product
has a two-index convolution formula on every output row. -/
theorem grid_product {T U a b W t k : ℕ} (hW : a+b<W) (hk : k<W)
    (f g : ℕ → ℕ → R) :
    ((grid T (a+1) f).eval ((X:R[X])^W) * (grid U (b+1) g).eval ((X:R[X])^W)).coeff (W*t+k) =
    ∑ ij ∈ Finset.antidiagonal t, ∑ uv ∈ Finset.antidiagonal k,
      (if ij.1<T ∧ uv.1<a+1 then f ij.1 uv.1 else 0) *
      (if ij.2<U ∧ uv.2<b+1 then g ij.2 uv.2 else 0) := by
  rw [unpack_product (fun i => grid_row_degree T a i f) (fun j => grid_row_degree U b j g) hW hk]
  simp only [grid_coeff]

end RadiiPolynomial.PackedPolynomial.Rectangular
