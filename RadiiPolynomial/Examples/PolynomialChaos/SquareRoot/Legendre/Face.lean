import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Certificate
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Radial

/-!
# Certified square root in the real Legendre algebra

The validation uses the signed bounds in the original coefficient norm. Its
uniqueness region is the full closed ball about the six printed coefficients.
-/

noncomputable section

namespace ChaosSquareRoot.Legendre

open Metric

/-- The squared equation has a unique root in the closed Legendre coefficient ball,
with the displacement bound returned by the radial theorem. -/
theorem root_with_error :
    ∃ x ∈ closedBall printedCenter (0.074 : ℝ), x * x = input ∧
      ‖x - printedCenter‖ ≤ 325500 / 4403747 ∧
      ∀ z ∈ closedBall printedCenter (0.074 : ℝ), z * z = input → z = x := by
  obtain ⟨hY, hZ, hC⟩ := actual_bounds
  obtain ⟨x, hx, hSq, hError, hUnique⟩ := ChaosSquareRoot.squareRoot_radial_closed
    (by norm_num : 0 < (0.074 : ℝ)) hY hZ hC (by norm_num) (by norm_num)
  exact ⟨x, hx, hSq, hError.trans (by norm_num), hUnique⟩

end ChaosSquareRoot.Legendre
