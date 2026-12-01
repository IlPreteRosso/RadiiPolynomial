import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentData

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open LeanCert.Core

set_option maxRecDepth 12000 in
theorem gravity_moment_domains : MomentDomains gravity (1/2) := by
  unfold MomentDomains
  native_decide

set_option maxRecDepth 12000 in
theorem gravity_moment_raw_bound : (liftedMomentBox gravity (1/2)).hi.toRat ≤ 102/10^22 := by
  native_decide

theorem gravity_liftedMoment_le : liftedMoment gravity (1/2) ≤ (102/10^22 : ℝ) := by
  have h := liftedMoment_upper gravity (1/2) gravity_moment_domains gravity_moment_raw_bound
  push_cast at h
  exact h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
