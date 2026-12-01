import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head0

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid0 := scaleInverseGrid inverseInput0

theorem grid0_sound : grid0 = scaleInverseGrid inverseInput0 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
