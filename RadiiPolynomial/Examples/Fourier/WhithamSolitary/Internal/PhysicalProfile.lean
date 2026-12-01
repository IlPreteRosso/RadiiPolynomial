import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

noncomputable section
open MeasureTheory Filter Complex
open scoped FourierTransform Topology

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem graphRealize_continuous (m : GraphModel) (u : GraphState) : Continuous (graphRealize m u) :=
  Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (graphSpectrum_integrable m u))

theorem graphRealize_even (m : GraphModel) (u : GraphState) : Function.Even (graphRealize m u) := by
  intro x
  have he := Real.fourier_congr_ae (graphSpectrum_even m u) x
  have h := congrArg Complex.re he
  change (𝓕⁻ (graphSpectrum m u) (-x)).re = (𝓕⁻ (graphSpectrum m u) x).re
  rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact h.symm

theorem graphRealize_decays (m : GraphModel) (u : GraphState) :
    Tendsto (graphRealize m u) (cocompact ℝ) (𝓝 0) := by
  have h := Real.zero_at_infty_fourier (fun x => graphSpectrum m u (-x))
  rw [← Real.fourierInv_eq_fourier_comp_neg] at h
  have hR := Complex.continuous_re.continuousAt (x:=0)
  simpa only [Complex.zero_re] using (show Tendsto (graphRealize m u) _ (𝓝 (Complex.re 0)) from hR.tendsto.comp h)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
