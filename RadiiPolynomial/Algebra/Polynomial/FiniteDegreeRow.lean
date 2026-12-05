import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.BigOperators
import Lean.Elab.Tactic.Omega

/-!
# Finite rational rows indexed by degree

A row reads as zero above its stored size. Product uses an explicitly supplied
column table. Its full coefficient formula requires the stated degree support
law; the type does not assert any particular multiplication.
-/

namespace RadiiPolynomial

/-- Finite rational coefficients in ascending degree, padded by zeros. -/
structure DegreeRow where
  /-- Number of stored entries. -/
  size : ℕ
  /-- The stored coefficients, indexed from degree zero. -/
  values : Fin size → ℚ

namespace DegreeRow

/-- Read the coefficient of degree `k`, returning zero beyond the stored entries. -/
def coeff (a : DegreeRow) (k : ℕ) : ℚ :=
  if hk : k < a.size then a.values ⟨k, hk⟩ else 0

/-- Degrees at or above the stored length have zero coefficient. -/
@[simp] theorem coeff_of_le (a : DegreeRow) {k : ℕ} (hk : a.size ≤ k) : a.coeff k = 0 :=
  dite_eq_right (not_lt.mpr hk)

/-- Subtract coefficient by coefficient, padding the shorter input by zeros. -/
def subtract (a b : DegreeRow) : DegreeRow :=
  ⟨max a.size b.size, fun k => a.coeff k - b.coeff k⟩

/-- Subtraction gives the difference of coefficients at every degree. -/
@[simp] theorem coeff_subtract (a b : DegreeRow) (k : ℕ) :
    (a.subtract b).coeff k = a.coeff k - b.coeff k := by
  by_cases hk : k < max a.size b.size
  · exact dite_eq_left hk
  · rw [coeff_of_le _ (Nat.le_of_not_lt hk), coeff_of_le _ (by omega), coeff_of_le _ (by omega),
      sub_self]

/-- Scale all coefficients by the rational number `q`. -/
def scale (q : ℚ) (a : DegreeRow) : DegreeRow :=
  ⟨a.size, fun k => q * a.values k⟩

/-- Scaling commutes with coefficient extraction, including outside the support. -/
@[simp] theorem coeff_scale (q : ℚ) (a : DegreeRow) (k : ℕ) :
    (a.scale q).coeff k = q * a.coeff k := by
  by_cases hk : k < a.size <;> simp [scale, coeff, hk]

/-- Multiply finite vectors using a column table through the product degree bound. -/
def product (column : ℕ → ℕ → ℕ → ℚ) (a b : DegreeRow) : DegreeRow :=
  ⟨a.size + b.size - 1, fun k =>
    ∑ m ∈ Finset.range a.size, ∑ n ∈ Finset.range b.size,
      (a.coeff m * b.coeff n) * column m n k.val⟩

/-- The table sum gives each output coefficient, including zeros past the degree bound. -/
@[simp] theorem coeff_product {column : ℕ → ℕ → ℕ → ℚ}
    (hcolumn : ∀ m n k, m + n < k → column m n k = 0) (a b : DegreeRow) (k : ℕ) :
    (product column a b).coeff k =
      ∑ m ∈ Finset.range a.size, ∑ n ∈ Finset.range b.size,
        (a.coeff m * b.coeff n) * column m n k := by
  by_cases hk : k < (product column a b).size
  · exact dite_eq_left hk
  · rw [coeff_of_le _ (Nat.le_of_not_lt hk)]
    symm
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    simp only [Finset.mem_range] at hm hn
    change ¬k < a.size + b.size - 1 at hk
    rw [hcolumn m n k (by omega : m + n < k), mul_zero]

/-- Sum the absolute values in the stored row. -/
def mass (a : DegreeRow) : ℚ := ∑ k ∈ Finset.range a.size, |a.coeff k|

/-- The scalar constant at degree zero. -/
def const (q : ℚ) : DegreeRow := ⟨1, fun _ => q⟩

/-- Add two rows, padding the shorter row with zeros. -/
def add (a b : DegreeRow) : DegreeRow :=
  ⟨max a.size b.size, fun k => a.coeff k + b.coeff k⟩

@[simp] theorem coeff_add (a b : DegreeRow) (k : ℕ) :
    (a.add b).coeff k = a.coeff k + b.coeff k := by
  by_cases hk : k < max a.size b.size
  · exact dite_eq_left hk
  · rw [coeff_of_le _ (Nat.le_of_not_lt hk), coeff_of_le _ (by omega), coeff_of_le _ (by omega),
      zero_add]

/-- Negation is entrywise. -/
def neg (a : DegreeRow) : DegreeRow := a.scale (-1)

/-- Primitive finite operations for a degree-bounded multiplication table. -/
def ops (column : ℕ → ℕ → ℕ → ℚ) : MvPolyBridge.CompPoly.Ops DegreeRow where
  constant := const
  add := add
  sub := subtract
  mul := product column
  neg := neg
  scale := scale

end DegreeRow

end RadiiPolynomial
