import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.DerivativeMomentData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GravityMoment

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open LeanCert.Core

def gravityDerivativeSup : CenterTerm → ℚ
  | .zero => 8/100
  | .first => 15/100
  | .second => 1/3

def gravityDerivativeMoment : CenterTerm → ℚ
  | .zero => 1/10^22
  | .first => 1/10^21
  | .second => 1/10^21

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem gravityDerivative_mass (k : CenterTerm) :
    termAmplitudeMass k gravity ≤ gravityDerivativeSup k := by
  cases k <;> native_decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem gravityDerivative_moment_bound (k : CenterTerm) :
    signedTermMoment k gravity (1/2) ≤ (gravityDerivativeMoment k : ℝ) := by
  apply signedTermMoment_le k gravity (1/2) gravity_moment_domains
  cases k <;> native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
