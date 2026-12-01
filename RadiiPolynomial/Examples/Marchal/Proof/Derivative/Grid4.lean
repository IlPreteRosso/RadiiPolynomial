import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head4

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid4 := scaleInverseGrid inverseInput4

theorem grid4_sound : grid4 = scaleInverseGrid inverseInput4 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
