import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block00
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block01
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block02
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block03
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block04
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block05
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block06
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block07
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block08
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block09
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block10
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block11
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block12
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem gravity_all_rows (i : Fin 801) : rowCheck (prepared .gravityCase) i.val = true := by
  have hi := i.isLt
  by_cases h0 : i.val < 64
  · exact rowCheck_from_block .gravityCase 0 64 i.val gravity_block_00 (by omega) (by omega)
  by_cases h1 : i.val < 128
  · exact rowCheck_from_block .gravityCase 64 64 i.val gravity_block_01 (by omega) (by omega)
  by_cases h2 : i.val < 192
  · exact rowCheck_from_block .gravityCase 128 64 i.val gravity_block_02 (by omega) (by omega)
  by_cases h3 : i.val < 256
  · exact rowCheck_from_block .gravityCase 192 64 i.val gravity_block_03 (by omega) (by omega)
  by_cases h4 : i.val < 320
  · exact rowCheck_from_block .gravityCase 256 64 i.val gravity_block_04 (by omega) (by omega)
  by_cases h5 : i.val < 384
  · exact rowCheck_from_block .gravityCase 320 64 i.val gravity_block_05 (by omega) (by omega)
  by_cases h6 : i.val < 448
  · exact rowCheck_from_block .gravityCase 384 64 i.val gravity_block_06 (by omega) (by omega)
  by_cases h7 : i.val < 512
  · exact rowCheck_from_block .gravityCase 448 64 i.val gravity_block_07 (by omega) (by omega)
  by_cases h8 : i.val < 576
  · exact rowCheck_from_block .gravityCase 512 64 i.val gravity_block_08 (by omega) (by omega)
  by_cases h9 : i.val < 640
  · exact rowCheck_from_block .gravityCase 576 64 i.val gravity_block_09 (by omega) (by omega)
  by_cases h10 : i.val < 704
  · exact rowCheck_from_block .gravityCase 640 64 i.val gravity_block_10 (by omega) (by omega)
  by_cases h11 : i.val < 768
  · exact rowCheck_from_block .gravityCase 704 64 i.val gravity_block_11 (by omega) (by omega)
  exact rowCheck_from_block .gravityCase 768 33 i.val gravity_block_12 (by omega) (by omega)

theorem capillary_all_rows (i : Fin 501) : rowCheck (prepared .capillaryCase) i.val = true := by
  have hi := i.isLt
  by_cases h0 : i.val < 64
  · exact rowCheck_from_block .capillaryCase 0 64 i.val capillary_block_00 (by omega) (by omega)
  by_cases h1 : i.val < 128
  · exact rowCheck_from_block .capillaryCase 64 64 i.val capillary_block_01 (by omega) (by omega)
  by_cases h2 : i.val < 192
  · exact rowCheck_from_block .capillaryCase 128 64 i.val capillary_block_02 (by omega) (by omega)
  by_cases h3 : i.val < 256
  · exact rowCheck_from_block .capillaryCase 192 64 i.val capillary_block_03 (by omega) (by omega)
  by_cases h4 : i.val < 320
  · exact rowCheck_from_block .capillaryCase 256 64 i.val capillary_block_04 (by omega) (by omega)
  by_cases h5 : i.val < 384
  · exact rowCheck_from_block .capillaryCase 320 64 i.val capillary_block_05 (by omega) (by omega)
  by_cases h6 : i.val < 448
  · exact rowCheck_from_block .capillaryCase 384 64 i.val capillary_block_06 (by omega) (by omega)
  exact rowCheck_from_block .capillaryCase 448 53 i.val capillary_block_07 (by omega) (by omega)

theorem all_row_checks (w : WaveCase) (i : Fin (w.data.order+1)) :
    rowCheck (prepared w) i.val = true := by
  cases w with
  | gravityCase => exact gravity_all_rows i
  | capillaryCase => exact capillary_all_rows i

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
