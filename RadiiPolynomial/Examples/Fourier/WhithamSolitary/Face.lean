import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Consumer

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The two selected Whitham solitary profiles with their verified uniform
physical errors and separation at the origin. -/
theorem whitham_profiles : ObservedWhithamPair :=
  Internal.Periodic.actual_observed_whitham_pair

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
