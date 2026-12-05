import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core

/-!
# Expressions for the multiplier-preconditioned square-root equation

The data variables are the approximate inverse, the center and the input.
These expressions compute the signed quantities before taking any norm.
-/

namespace RadiiPolynomial.SquareRoot

open MvPolyBridge

/-- The preconditioned residual, as a function of the inverse, center, and input. -/
def residual : CompPoly 3 := .X 0 * (.X 1 * .X 1 - .X 2)

/-- The signed derivative defect, as a function of the inverse and center. -/
def defect : CompPoly 2 := .C 1 - .smul 2 (.X 0 * .X 1)

theorem evalBanach_residual {A : Type*} [CommRing A] [Algebra ℝ A] (x : Fin 3 → A) :
    residual.evalBanach x = x 0 * (x 1 * x 1 - x 2) := rfl

theorem evalBanach_defect {A : Type*} [CommRing A] [Algebra ℝ A] (x : Fin 2 → A) :
    defect.evalBanach x = 1 - 2 * x 0 * x 1 := by
  change algebraMap ℝ A ((1 : ℚ) : ℝ) -
    ((2 : ℚ) : ℝ) • (x 0 * x 1) = _
  simp only [Rat.cast_one, Rat.cast_ofNat, map_one, Algebra.smul_def, map_ofNat, mul_assoc]

end RadiiPolynomial.SquareRoot
