import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowCheck
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem gravity_block_02 : rowsCheck .gravityCase 128 64 = true := by native_decide

theorem capillary_block_02 : rowsCheck .capillaryCase 128 64 = true := by native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
