import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.DerivativeMomentData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryMoment

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open LeanCert.Core

def capillaryDerivativeSup : CenterTerm → ℚ
  | .zero => 22/100
  | .first => 1
  | .second => 2/3

def capillaryDerivativeMoment : CenterTerm → ℚ
  | .zero => 1/10^21
  | .first => 7/10^21
  | .second => 4/10^21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem capillaryDerivative_mass (k : CenterTerm) :
    termAmplitudeMass k capillary ≤ capillaryDerivativeSup k := by
  cases k <;> native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem capillaryDerivative_moment_bound (k : CenterTerm) :
    signedTermMoment k capillary (1/4) ≤ (capillaryDerivativeMoment k : ℝ) := by
  apply signedTermMoment_le k capillary (1/4) capillary_moment_domains
  cases k <;> native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
