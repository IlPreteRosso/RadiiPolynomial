import RadiiPolynomial.Examples.Fourier.WhithamSolitary.GraphState

noncomputable section
open MeasureTheory
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- Fourier residual of (M_T − c)u + u² = 0 for a graph state. -/
def fourierResidual (m : GraphModel) (u : GraphState) (ξ : ℝ) : ℂ :=
  (↑(whithamSymbol m.surfaceTension (2*Real.pi*ξ) - m.speed) : ℂ) * graphSpectrum m u ξ +
    𝓕 (fun x : ℝ => (↑((graphRealize m u x)^2) : ℂ)) ξ

def solvesFourier (m : GraphModel) (u : GraphState) : Prop :=
  ∀ᵐ ξ ∂volume, fourierResidual m u ξ = 0

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
