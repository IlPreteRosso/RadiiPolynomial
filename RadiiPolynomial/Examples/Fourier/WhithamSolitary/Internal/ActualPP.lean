import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadHead
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualBounds

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

def ppCap : WaveCase → ℝ
  | .gravityCase => 1/100
  | .capillaryCase => 1/1000

theorem wave_pp_bound (w : WaveCase) (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x) :
    ‖lowCut w.data.order (waveDefect w (lowCut w.data.order x))‖ ≤
      ppCap w * ‖lowCut w.data.order x‖ := by
  apply pp_bound_of_finite w x he hr
  cases w
  · exact gravity_finite_defect
  · exact capillary_finite_defect_strong

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
