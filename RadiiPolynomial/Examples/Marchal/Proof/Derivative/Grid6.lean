import RadiiPolynomial.Examples.Marchal.Proof.Derivative.InverseGrid
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head6

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def grid6 := scaleInverseGrid inverseInput6

theorem grid6_sound : grid6 = scaleInverseGrid inverseInput6 := rfl

end RadiiPolynomial.Examples.Marchal.Internal.Validation
