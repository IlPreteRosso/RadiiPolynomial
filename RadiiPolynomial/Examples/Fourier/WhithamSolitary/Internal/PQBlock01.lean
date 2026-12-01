import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQCheck
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem gravity_pq_block_01 : pqRowsCheck .gravityCase 64 64 = true := by native_decide

theorem capillary_pq_block_01 : pqRowsCheck .capillaryCase 64 64 = true := by native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
