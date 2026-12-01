import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowCheck
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem gravity_block_04 : rowsCheck .gravityCase 256 64 = true := by native_decide

theorem capillary_block_04 : rowsCheck .capillaryCase 256 64 = true := by native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
