import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock256

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput256Readback :
    inputWitnessCheck (groupsInWindow 256 32) 256 32 inputs256 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
