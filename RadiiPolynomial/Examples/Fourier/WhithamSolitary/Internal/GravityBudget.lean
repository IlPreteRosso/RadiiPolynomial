import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailGridCheck

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem gravity_boundary_native :
    boundaryBlock .gravityCase 0 (WaveCase.data .gravityCase).order.succ * 10000^2 ≤
    183^2*symbolGrid.toNat^2 := by
  native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
