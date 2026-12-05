import RadiiPolynomial.Certification.FinitePolynomial.Exact

/-!
# Example 2.4.5 — Certificate

Verification of f(x) = x² - 2 near x̄ = 13/10 on the closed ball of radius r₀ = 3/20.
The exact polynomial and rational Newton proposal determine the bounds
over the chosen ball. The scalar gate is checked in the kernel.
-/

open scoped Topology BigOperators
open Metric Set Filter ContinuousLinearMap
open RadiiPolynomial
open MvPolyBridge

namespace Example245.Cert

/-! ## Parameter definitions -/

noncomputable abbrev f     : ℝ → ℝ := fun x => x ^ 2 - 2
noncomputable abbrev xBar  : ℝ := 13 / 10
noncomputable abbrev r₀    : ℝ := 3 / 20

/-! ## Certificate data -/

private def square : CompPoly 1 := .mul (.X 0) (.X 0)
private def proposal : FiniteNewton 1 := ⟨![13 / 10], !![19 / 50]⟩

theorem sqrt2 :
    ∃! xTilde ∈ closedBall (xBar : ℝ) r₀, xTilde ^ 2 = 2 := by
  have h : (proposal.forRhs ![square] ![2] (3/20)).Accepts := by decide +kernel
  simpa [square, proposal, CompPoly.evalBanach, pow_two, xBar, r₀] using
    proposal.scalar_rhs ℝ ![square] ![2] (3/20) h

theorem main_theorem :
    ∃! xTilde ∈ closedBall xBar r₀, f xTilde = 0 := by
  simpa only [f, sub_eq_zero] using sqrt2

end Example245.Cert
