import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RegularizedTerms
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CenterTermProfile
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GravityDerivativeNumerics
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryDerivativeNumerics

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def gravitySmoothedError : CenterTerm → ℝ
  | .zero => 1/10^6
  | .first => 7/10000
  | .second => 7/10000

def capillarySmoothedError : CenterTerm → ℝ
  | .zero => 1/10^6
  | .first => 24/10000
  | .second => 18/10000

theorem gravity_smoothed_error_sq (k : CenterTerm) :
    (101/100)*(8/(1/2))*(gravityKernelConstant k)^2*
      exponentialMoment (1/2) gravity.halfWidth (fun x => (actualTermProfile k gravity x:ℂ)) ≤
        (gravitySmoothedError k)^2 := by
  calc
    _ ≤ (101/100)*(8/(1/2))*(gravityKernelConstant k)^2*(gravityDerivativeMoment k:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : 0 < gravity.halfWidth := by decide
      convert termMoment_le k gravity hd (1/2) (by norm_num)
        (by cases k <;> norm_num [gravityDerivativeMoment]) (gravityDerivative_moment_bound k) using 1; norm_num
    _ ≤ _ := by cases k <;> norm_num [gravityDerivativeMoment,gravityKernelConstant,gravitySmoothedError]

theorem capillary_smoothed_error_sq (k : CenterTerm) :
    (101/100)*(8/(1/4))*(capillaryKernelConstant k)^2*
      exponentialMoment (1/4) capillary.halfWidth (fun x => (actualTermProfile k capillary x:ℂ)) ≤
        (capillarySmoothedError k)^2 := by
  calc
    _ ≤ (101/100)*(8/(1/4))*(capillaryKernelConstant k)^2*(capillaryDerivativeMoment k:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : 0 < capillary.halfWidth := by decide
      convert termMoment_le k capillary hd (1/4) (by norm_num)
        (by cases k <;> norm_num [capillaryDerivativeMoment]) (capillaryDerivative_moment_bound k) using 1; norm_num
    _ ≤ _ := by cases k <;> norm_num [capillaryDerivativeMoment,capillaryKernelConstant,capillarySmoothedError]

theorem gravity_termProfile_sup (k : CenterTerm) (x : ℝ) :
    ‖(actualTermProfile k gravity x:ℂ)‖ ≤ (gravityDerivativeSup k:ℝ) :=
  (actualTermProfile_norm_le k gravity x).trans (by exact_mod_cast gravityDerivative_mass k)

theorem capillary_termProfile_sup (k : CenterTerm) (x : ℝ) :
    ‖(actualTermProfile k capillary x:ℂ)‖ ≤ (capillaryDerivativeSup k:ℝ) :=
  (actualTermProfile_norm_le k capillary x).trans (by exact_mod_cast capillaryDerivative_mass k)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
