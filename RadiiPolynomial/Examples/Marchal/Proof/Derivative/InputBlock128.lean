import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock128

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput128Readback :
    inputWitnessCheck (groupsInWindow 128 32) 128 32 inputs128 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
