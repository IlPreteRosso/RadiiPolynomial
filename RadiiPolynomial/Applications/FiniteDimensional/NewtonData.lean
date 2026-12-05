import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

/-! # Rational data for a square Newton proposal -/
namespace RadiiPolynomial

/-- A rational centre and a linear return, indexed by output row and input
column. The equation, numerical right-hand-side description and test radius
are chosen independently of these data. -/
structure FiniteNewton (n : ℕ) where
  center : Fin n → ℚ
  inverse : Matrix (Fin n) (Fin n) ℚ

namespace FiniteNewton
variable {n : ℕ}

/-- The largest nonnegative cost among the finite rows. -/
def rowMax (f : Fin n → ℚ) : ℚ := Finset.univ.fold max 0 f

theorem rowMax_nonneg (f : Fin n → ℚ) : 0 ≤ rowMax f := by
  rw [rowMax, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem le_rowMax (f : Fin n → ℚ) (i : Fin n) : f i ≤ rowMax f := by
  rw [rowMax, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩

end FiniteNewton
end RadiiPolynomial
