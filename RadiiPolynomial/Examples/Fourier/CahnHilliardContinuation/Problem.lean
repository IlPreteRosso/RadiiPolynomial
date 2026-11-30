import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Numbers

/-! The fixed data and mathematical target for the pinched chart.
See Breden–Hénot, arXiv:2609.22689v1, §4.1, equations (54)–(57).
The radius is measured about the corresponding regenerated order-24 center. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

/-- A single coefficient family gives a classical solution at every
physical parameter, with the advertised enclosure in integral mass. -/
def NeumannBranchGoal : Prop :=
  ∃ u : Family, CosineFamily u ∧ ‖u - approximation‖ < 0.0000411693 ∧
    ∀ p ∈ region, ∃ s ∈ square, pinchedSource s = p ∧
      let f := profile (slice s u)
      ContDiff ℝ 2 f ∧ deriv f 0 = 0 ∧ deriv f 1 = 0 ∧
        (∀ y : ℝ, deriv (deriv f) y + p.2 * (f y - f y ^ 3 - p.1) = 0) ∧
        |(∫ y in (0 : ℝ)..1, f y) -
          (∫ y in (0 : ℝ)..1, profile (slice s approximation) y)| ≤ 0.0000411693

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
