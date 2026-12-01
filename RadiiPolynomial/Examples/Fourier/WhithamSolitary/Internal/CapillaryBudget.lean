import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailGridCheck

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem capillary_boundary_native :
    boundaryBlock .capillaryCase 0 (WaveCase.data .capillaryCase).order.succ * 10000^2 ≤
    284^2*symbolGrid.toNat^2 := by
  native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
