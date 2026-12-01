import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head1

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid1 := scaleInverseGrid inverseInput1

theorem grid1_sound : grid1 = scaleInverseGrid inverseInput1 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
