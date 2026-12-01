import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CompactDecoder

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact

def gravityEncoded : String := include_str "gravity-q32.hex"
def capillaryEncoded : String := include_str "capillary-q32.hex"
def gravityDecoded : Option (Array Int) := decode 801 801 gravityEncoded
def capillaryDecoded : Option (Array Int) := decode 501 501 capillaryEncoded
def gravityNums : Array Int := gravityDecoded.getD #[]
def capillaryNums : Array Int := capillaryDecoded.getD #[]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact
