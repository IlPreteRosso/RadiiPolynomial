import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualPQBounds
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ObservedFromMass

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

/-- The two Whitham profiles follow from the checked finite sums for the head-to-tail block and the remaining operator estimates. -/
theorem actual_observed_whitham_pair : RadiiPolynomial.Examples.Fourier.WhithamSolitary.ObservedWhithamPair :=
  observed_pair_from_two_sums gravity_pq_mass capillary_pq_mass

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
