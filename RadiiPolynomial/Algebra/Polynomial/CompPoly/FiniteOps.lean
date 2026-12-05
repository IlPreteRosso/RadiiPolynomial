import RadiiPolynomial.Algebra.Polynomial.CompPoly.Finite
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation

/-! The computable operations on rational atom lists, used by the explicit interpreter. -/

namespace MvPolyBridge.FinCoeff

variable {I : Type*} [AddCommMonoid I] [DecidableEq I]

/-- The explicit operations of the existing finite Cauchy presentation. -/
def ops : CompPoly.Ops (FinCoeff I ℚ) where
  constant := const
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  scale := (· • ·)

end MvPolyBridge.FinCoeff
