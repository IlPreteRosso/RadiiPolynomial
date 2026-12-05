import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation
import RadiiPolynomial.Algebra.Polynomial.FiniteDegreeRow
import RadiiPolynomial.Analysis.NormedAlgebra.FiniteSynthesis

/-!
# Interpretation of a finite degree table

The recipe consumes the unit atom and the exact finite product of each atom
pair. The degree support law is used when enlarging a column by padding. The
same recipe applies to monomial and distributed polynomial multiplication.
-/

namespace RadiiPolynomial.DegreeRow

open MvPolyBridge.CompPoly
open scoped BigOperators

variable {A : Type*}

/-- Interpret a zero-padded row by its actual marked atoms. -/
def decode [AddCommGroup A] [Module ℝ A] (atom : ℕ → A) (a : DegreeRow) : A :=
  FiniteSynthesis.eval atom (Finset.range a.size) a.coeff

section Linear

variable [AddCommGroup A] [Module ℝ A]

theorem decode_const (atom : ℕ → A) (q : ℚ) :
    decode atom (const q) = (q : ℝ) • atom 0 := by
  simp [decode, FiniteSynthesis.eval, const, coeff]

private theorem pad (atom : ℕ → A) (a : DegreeRow) {n : ℕ} (hn : a.size ≤ n) :
    decode atom a = FiniteSynthesis.eval atom (Finset.range n) a.coeff :=
  FiniteSynthesis.eval_mono atom (Finset.range_mono hn) a.coeff fun _ _ hk =>
    coeff_of_le a (Nat.le_of_not_lt fun h => hk (Finset.mem_range.mpr h))

theorem decode_add (atom : ℕ → A) (a b : DegreeRow) :
    decode atom (a.add b) = decode atom a + decode atom b := by
  rw [pad atom a (le_max_left a.size b.size), pad atom b (le_max_right a.size b.size)]
  change FiniteSynthesis.eval atom (Finset.range (max a.size b.size)) (a.add b).coeff = _
  simp only [FiniteSynthesis.eval, coeff_add, Rat.cast_add, add_smul, Finset.sum_add_distrib]

theorem decode_subtract (atom : ℕ → A) (a b : DegreeRow) :
    decode atom (a.subtract b) = decode atom a - decode atom b := by
  rw [pad atom a (le_max_left a.size b.size), pad atom b (le_max_right a.size b.size)]
  change FiniteSynthesis.eval atom (Finset.range (max a.size b.size)) (fun k => (a.subtract b).coeff k) = _
  simpa only [coeff_subtract] using
    FiniteSynthesis.eval_sub atom (Finset.range (max a.size b.size)) a.coeff b.coeff

theorem decode_scale (atom : ℕ → A) (q : ℚ) (a : DegreeRow) :
    decode atom (a.scale q) = (q : ℝ) • decode atom a := by
  change FiniteSynthesis.eval atom (Finset.range a.size) (fun k => (a.scale q).coeff k) = (q : ℝ) • FiniteSynthesis.eval atom (Finset.range a.size) a.coeff
  simpa only [coeff_scale] using FiniteSynthesis.eval_smul atom (Finset.range a.size) q a.coeff

theorem coord_decode (atom : ℕ → A) (coord : ℕ → A →ₗ[ℝ] ℝ)
    (hcoord : ∀ i j, coord j (atom i) = if i = j then 1 else 0)
    (a : DegreeRow) (j : ℕ) : coord j (decode atom a) = (a.coeff j : ℝ) := by
  rw [decode, FiniteSynthesis.coord_eval atom coord hcoord]
  by_cases hj : j < a.size
  · simp [hj]
  · simp [hj, coeff_of_le a (Nat.le_of_not_lt hj)]

end Linear

/-- Multiply two exact finite descriptions using an admitted atom table. -/
theorem decode_product [Ring A] [Algebra ℝ A] (atom : ℕ → A)
    {column : ℕ → ℕ → ℕ → ℚ} (hdegree : ∀ i j k, i + j < k → column i j k = 0)
    (hcolumn : ∀ i j, atom i * atom j =
      FiniteSynthesis.eval atom (Finset.range (i + j + 1)) (column i j))
    (a b : DegreeRow) : decode atom (product column a b) = decode atom a * decode atom b := by
  change FiniteSynthesis.eval atom (Finset.range (a.size + b.size - 1))
    (fun k => (product column a b).coeff k) = _
  simp only [coeff_product hdegree]
  apply FiniteSynthesis.eval_product
  intro i hi j hj
  rw [hcolumn i j]
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  apply FiniteSynthesis.eval_mono atom (Finset.range_mono (by omega))
  intro k _ hk
  have hk' : ¬k < i + j + 1 := fun h => hk (Finset.mem_range.mpr h)
  exact hdegree i j k (by omega)

/-- Make a polynomial decoder from the atom unit and product laws. -/
theorem exactDecoder [CommRing A] [Algebra ℝ A] (atom : ℕ → A)
    (hunit : atom 0 = 1) {column : ℕ → ℕ → ℕ → ℚ}
    (hdegree : ∀ i j k, i + j < k → column i j k = 0)
    (hcolumn : ∀ i j, atom i * atom j =
      FiniteSynthesis.eval atom (Finset.range (i + j + 1)) (column i j)) :
    ExactDecoder (ops column) (decode atom) where
  constant q := by
    rw [show (ops column).constant q = const q from rfl, decode_const, hunit, Algebra.smul_def,
      mul_one]
  add := decode_add atom
  sub := decode_subtract atom
  mul := decode_product atom hdegree hcolumn
  neg a := by
    show decode atom (scale (-1) a) = -decode atom a
    simp [decode_scale]
  scale := decode_scale atom

end RadiiPolynomial.DegreeRow
