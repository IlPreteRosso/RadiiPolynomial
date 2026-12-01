import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head2

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid2 := scaleInverseGrid inverseInput2

theorem grid2_sound : grid2 = scaleInverseGrid inverseInput2 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
