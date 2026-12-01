import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

/-! A packed leaf has the rectangular polynomial semantics used by the
computed residual. In particular, padding and a time factor in a product
cannot shift a coefficient into the next Chebyshev mode. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

open RadiiPolynomial.PackedPolynomial
open RadiiPolynomial.PackedPolynomial.Rectangular
open RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open Polynomial
open scoped Polynomial

theorem coefficient_table (a : Array ℤ) (i : ℕ) :
    (expressionTable a).poly.coeff i = a[i]?.getD 0 := by
  rw [expressionTable, table_coeff]
  split_ifs with small
  · rw [Nat.zero_add]
  · have h : a.size ≤ i := (Nat.lt_log2_self (n := a.size)).le.trans (Nat.le_of_not_gt small)
    simp [Array.getElem?_eq_none h]

noncomputable def flattenGrid (k n : ℕ) (f : ℤ → ℤ → ℤ) : ℤ[X] :=
  (grid (2*n+1) (2*k+1) (fun j i => f i j)).eval (X^W)

def gridRow (k n : ℕ) (f : ℤ → ℤ → ℤ) : Array ℤ :=
  Array.ofFn (fun i : Fin (address (2*k) (2*n)+1) =>
    if i.val % W ≤ 2*k then f ((i.val % W : ℕ):ℤ) ((i.val / W : ℕ):ℤ) else 0)

theorem flattenGrid_eq_table (k n : ℕ) (f : ℤ → ℤ → ℤ) (hk : 2*k < W) :
    flattenGrid k n f = (expressionTable (gridRow k n f)).poly := by
  ext i
  have hi : i % W < W := Nat.mod_lt _ (by decide)
  have hd (j : ℕ) : ((grid (2*n+1) (2*k+1) (fun j i => f i j)).coeff j).natDegree < W :=
    (grid_row_degree _ _ _ _).trans_lt hk
  have h := coeff_unwrap (t := i/W) hi hd
  rw [Nat.div_add_mod] at h
  unfold flattenGrid
  rw [h,grid_coeff,coefficient_table]
  have heq : i = W*(i/W) + i%W := by
    exact (Nat.div_add_mod i W).symm
  by_cases hk' : i%W ≤ 2*k
  · by_cases hn : i/W ≤ 2*n
    · have hb : i < (gridRow k n f).size := by
        simp only [gridRow, Array.size_ofFn]
        rw [heq]
        exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left _ hn) hk')
      have good : i/W<2*n+1 ∧ i%W<2*k+1 := by omega
      rw [ite_eq_left good, Array.getElem?_eq_getElem hb]
      simp only [gridRow, Array.getElem_ofFn, ite_eq_left hk', Option.getD_some]
    · have hb : (gridRow k n f).size ≤ i := by
        simp only [gridRow, Array.size_ofFn]
        change W*(2*n)+2*k+1 ≤ _
        calc
          _ ≤ W*(2*n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ ≤ W*(i/W) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ i := (Nat.le_add_right _ _).trans (Nat.div_add_mod i W).le
      have bad : ¬(i/W<2*n+1 ∧ i%W<2*k+1) := by omega
      simp only [bad, ite_false, Array.getElem?_eq_none hb, Option.getD_none]
  · have bad : ¬(i/W<2*n+1 ∧ i%W<2*k+1) := by omega
    by_cases hb : i < (gridRow k n f).size
    · rw [ite_eq_right bad, Array.getElem?_eq_getElem hb]
      simp only [gridRow, Array.getElem_ofFn, ite_eq_right hk', Option.getD_some]
    · simp only [bad, ite_false, Array.getElem?_eq_none (Nat.le_of_not_gt hb), Option.getD_none]

/-- The real part of a constructed rectangle has exactly the specified
nonnegative-coordinate polynomial before the two Laurent offsets. -/
theorem make_re_poly (k n d : ℕ) (f : ℤ → ℤ → ℤ × ℤ) (h : 2*k < W) :
    (make k n d f).val.re.poly = flattenGrid k n (fun i j => (f i j).1) := by
  rw [flattenGrid_eq_table _ _ _ h]
  simp only [make, gridRow, Array.map_ofFn, Function.comp_def, apply_ite]

theorem make_im_poly (k n d : ℕ) (f : ℤ → ℤ → ℤ × ℤ) (h : 2*k < W) :
    (make k n d f).val.im.poly = flattenGrid k n (fun i j => (f i j).2) := by
  rw [flattenGrid_eq_table _ _ _ h]
  simp only [make, gridRow, Array.map_ofFn, Function.comp_def, apply_ite]

end RadiiPolynomial.Examples.Marchal.Internal.Residual
