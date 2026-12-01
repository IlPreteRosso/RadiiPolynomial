import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentData

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open LeanCert.Core

set_option maxRecDepth 12000 in
theorem capillary_moment_domains : MomentDomains capillary (1/4) := by
  unfold MomentDomains
  native_decide

set_option maxRecDepth 12000 in
theorem capillary_moment_raw_bound : (liftedMomentBox capillary (1/4)).hi.toRat ≤ 140/10^22 := by
  native_decide

theorem capillary_liftedMoment_le : liftedMoment capillary (1/4) ≤ (140/10^22 : ℝ) := by
  have h := liftedMoment_upper capillary (1/4) capillary_moment_domains capillary_moment_raw_bound
  push_cast at h
  exact h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
