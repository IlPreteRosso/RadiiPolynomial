import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Rat

/-!
# Normalized Legendre recurrence

The same executable Bonnet recurrence evaluates in finite rational coefficient
data, polynomial rings and scalar algebras.
-/

namespace RadiiPolynomial.Legendre

/-- Evaluate the normalized Legendre recurrence with `P₀ = 1` and `P₁ = t`.
Only the operations used by the recurrence are required. -/
def evalRecurrence {A : Type*} [One A] [Mul A] [Sub A] [SMul ℚ A] (t : A) : ℕ → A
  | 0 => 1
  | 1 => t
  | n + 2 =>
    ((n + 2 : ℚ)⁻¹) • (((2 * (n + 1) + 1 : ℚ)) • (t * evalRecurrence t (n + 1)) -
      (n + 1 : ℚ) • evalRecurrence t n)

end RadiiPolynomial.Legendre
