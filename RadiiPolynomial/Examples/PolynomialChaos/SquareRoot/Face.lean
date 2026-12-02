import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Certificate
import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Radial

/-!
# Square root of a polynomial chaos input: the unique coefficient root

One application of the radial ball theorem `exists_zero_of_radial_derivative` to the
preconditioned square-root map `x ↦ a (x x − input)` gives a Banach-algebra square root from
three bounds on the multiplier `a`. The Table 1 bounds `table1_solver_data` give the unique
square root in the closed ball of radius `0.074` about the center. The radial error estimate
bounds this same root's distance to the center by `325500 / 4403747` in the even Laurent norm.
-/

noncomputable section

open ContinuousLinearMap Metric
open RadiiPolynomial

namespace ChaosSquareRoot.Face

/-- The Table 1 square root in the closed ball of radius `0.074` satisfies the radial error
bound in the even Laurent norm. Uniqueness holds on the original ball. -/
theorem table1_positive_square_root_series_with_error :
    ∃ x ∈ closedBall center 0.074, x * x = input ∧
      ‖x - center‖ ≤ 325500 / 4403747 ∧
      ∀ z ∈ closedBall center 0.074, z * z = input → z = x := by
  obtain ⟨hY, hZ, hC⟩ := table1_solver_data
  obtain ⟨x, hx, hFx, herror, hu⟩ :=
    squareRoot_radial_closed (by norm_num : 0 < (0.074 : ℝ)) hY hZ hC
      (by norm_num) (by norm_num)
  exact ⟨x, hx, hFx, herror.trans (by norm_num), hu⟩

/-- The input of Table 1 has exactly one square root in the closed ball of radius `0.074` about
the center, in the norm of the even Laurent algebra. -/
theorem table1_positive_square_root_series :
    ∃! x ∈ closedBall center 0.074, x * x = input := by
  obtain ⟨x, hx, hFx, _, hu⟩ := table1_positive_square_root_series_with_error
  exact ⟨x, ⟨hx, hFx⟩, fun z ⟨hz, hz0⟩ => hu z hz hz0⟩

end ChaosSquareRoot.Face
