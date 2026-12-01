import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head8

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid8 := scaleInverseGrid inverseInput8

theorem grid8_sound : grid8 = scaleInverseGrid inverseInput8 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
