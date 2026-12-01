import RadiiPolynomial.Examples.Fourier.ComplexHeat.PackedNumerics
import RadiiPolynomial.Certification.Arithmetic.Rectangular

/-!
Read back the checked packed integers as array coefficients of the
rectangular time and spatial product.
-/

noncomputable section
open scoped Polynomial
open Polynomial RadiiPolynomial.PackedPolynomial RadiiPolynomial.PackedPolynomial.Rectangular

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

theorem quadraticExpression_poly (i : ℕ) (hi : i < 256) (imag : Bool) :
    (quadraticExpression i imag).poly = (outputExpression i imag).poly := by
  have hc := packedPolynomial_checks ⟨i, hi⟩ imag
  have hz := Expr.zero_of_check _ _ hc.1 hc.2
  simpa only [subExpression_poly, sub_eq_zero] using hz

theorem inputExpression_eq_grid (i : ℕ) (imag : Bool) :
    (inputExpression i imag).poly =
      (grid 21 51 (fun t k => scaledComponent i t k imag)).eval ((X : ℤ[X])^101) := by
  ext n
  have hdiv : n % 101 < 101 := Nat.mod_lt _ (by decide)
  have heq : 101*(n/101) + n%101 = n := by omega
  have hgrid := coeff_unwrap (A := grid 21 51 (fun t k => scaledComponent i t k imag)) (t := n / 101)
    hdiv (fun j => by
      exact (grid_row_degree 21 50 j (fun t k => scaledComponent i t k imag)).trans_lt (by decide))
  rw [heq, grid_coeff] at hgrid
  rw [hgrid, inputExpression, table_coeff, zero_add]
  by_cases hn : n < 21*101
  · have hlt : n < (4096 : ℕ) := by omega
    have hd : n/101 < 21 := by omega
    simp [hlt, hd, inputTable, hn]
  · have hd : ¬n/101 < 21 := by omega
    simp [hd, inputTable, hn]

theorem coeff_quadratic_output (i : ℕ) (hi : i < 256) (j k : ℕ) (hj : j < 41) (hk : k < 101)
    (imag : Bool) :
    (outputTable i imag)[101*j+k]?.getD 0 = (quadraticExpression i imag).poly.coeff (101*j+k) := by
  rw [quadraticExpression_poly i hi imag, outputExpression, table_coeff, zero_add]
  exact (ite_eq_left (by omega)).symm

end RadiiPolynomial.Examples.Fourier.ComplexHeat
