import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head3

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid3 := scaleInverseGrid inverseInput3

theorem grid3_sound : grid3 = scaleInverseGrid inverseInput3 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
