import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head7

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid7 := scaleInverseGrid inverseInput7

theorem grid7_sound : grid7 = scaleInverseGrid inverseInput7 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
