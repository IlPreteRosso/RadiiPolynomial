import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head5

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid5 := scaleInverseGrid inverseInput5

theorem grid5_sound : grid5 = scaleInverseGrid inverseInput5 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
