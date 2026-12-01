import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Certificate

/-! The readback of a coefficient enclosure, centered on the decoded data.
This module takes the family zero and error bound as hypotheses. -/

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open Set Metric

theorem physical_enclosure_of_family_zero (u : Family) {r : ℝ}
    (hu : CosineFamily u) (hz : FamilySteadyMode u)
    (hr : ‖u - approximation‖ ≤ r) :
    ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧ SteadyMode p (slice s u) ∧
      |(∫ y in (0 : ℝ)..1, profile (slice s u) y) -
        (∫ y in (0 : ℝ)..1, profile (slice s approximation) y)| ≤ r := by
  exact pinched_integrated_mass_coverage u approximation hu cosine_approximation hz hr

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
