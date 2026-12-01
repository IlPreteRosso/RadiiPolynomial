import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CompactData

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact

theorem gravity_decode_shape : gravityDecoded.isSome = true ∧ gravityNums.size = 801*801 := by
  native_decide

theorem capillary_decode_shape : capillaryDecoded.isSome = true ∧ capillaryNums.size = 501*501 := by
  native_decide

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact
