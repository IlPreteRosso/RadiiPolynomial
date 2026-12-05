import RadiiPolynomial.Certification.PowerSeries.PolynomialZero
import RadiiPolynomial.Examples.PowerSeries.Example77.Problem
import RadiiPolynomial.Examples.PowerSeries.Example77.Numbers

/-! # A square root in the original weighted coefficient ball

The finite check prices the actual signed head, compares the analytic tail and
checks the radii polynomial. The separately recorded outward bounds can be
reused without changing the equation or the proposal.
-/
open RadiiPolynomial Example77 MvPolyBridge
namespace Example77.Cert

theorem reported_bounds : publishedBounds.Dominates (test.boundsAt r₀) := by decide +kernel

/-- The default solver uses its computed estimates directly. -/
theorem data_checks : test.Accepts r₀ := by decide +kernel

noncomputable def ν_val : PosReal := test.weight data_checks.1

noncomputable abbrev sol : l1Weighted ν_val := proposal.center ν_val

theorem forcing_eq_c : equation.forcing ν_val = c lam0 := by
  simp only [SeriesPolynomial.forcing, l1Weighted.ofRatArray, equation, c]
  congr 1
  simp

theorem residual_eq (a : l1Weighted ν_val) : equation.residual a = F lam0 a := by
  rw [SeriesPolynomial.residual, forcing_eq_c]
  rfl

theorem main_theorem :
    ∃! xTilde ∈ Metric.closedBall sol (r₀ : ℝ), F lam0 xTilde = 0 := by
  have h := test.existsUnique data_checks
  change ∃! x ∈ Metric.closedBall sol (r₀ : ℝ), equation.residual x = 0 at h
  simpa only [residual_eq] using h

end Example77.Cert
