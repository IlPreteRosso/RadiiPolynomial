import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Equation

open Filter
open scoped Topology
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The two selected Whitham branches, expressed through the prescribed
Fourier equation and physical observations. The profile enclosures use
the trace-corrected archived centers. -/
def ObservedWhithamPair : Prop :=
  ∃ u v : GraphState,
    solvesFourier gravityModel u ∧ solvesFourier capillaryModel v ∧
    Continuous (graphRealize gravityModel u) ∧ Function.Even (graphRealize gravityModel u) ∧
    Tendsto (graphRealize gravityModel u) (cocompact ℝ) (𝓝 0) ∧
    Continuous (graphRealize capillaryModel v) ∧ Function.Even (graphRealize capillaryModel v) ∧
    Tendsto (graphRealize capillaryModel v) (cocompact ℝ) (𝓝 0) ∧
    (∀ x : ℝ, |graphRealize gravityModel u x - gravity.center x| ≤ (8/10^6 : ℝ)) ∧
    (∀ x : ℝ, |graphRealize capillaryModel v x - capillary.center x| ≤ (12/10^6 : ℝ)) ∧
    (3/20 : ℝ) < graphRealize gravityModel u 0 ∧
    graphRealize capillaryModel v 0 < (-3/10 : ℝ) ∧
    (9/20 : ℝ) < graphRealize gravityModel u 0 - graphRealize capillaryModel v 0

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
