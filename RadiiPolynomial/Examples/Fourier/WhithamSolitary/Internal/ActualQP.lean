import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.QPCoupling
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RawEntries

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem wave_qp_bound (w : WaveCase) (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x) :
    ‖highCut w.data.order (waveDefect w (lowCut w.data.order x))‖ ≤
      (qpCap w : ℝ)*‖lowCut w.data.order x‖ :=
  qp_bound_of_weighted_read w (W_D_paired w) x he hr

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
