import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowCheck
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem gravity_block_01 : rowsCheck .gravityCase 64 64 = true := by native_decide

theorem capillary_block_01 : rowsCheck .capillaryCase 64 64 = true := by native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
