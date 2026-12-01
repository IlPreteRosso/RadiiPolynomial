import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQCheck
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem gravity_pq_block_05 : pqRowsCheck .gravityCase 320 64 = true := by native_decide

theorem capillary_pq_block_05 : pqRowsCheck .capillaryCase 320 64 = true := by native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
