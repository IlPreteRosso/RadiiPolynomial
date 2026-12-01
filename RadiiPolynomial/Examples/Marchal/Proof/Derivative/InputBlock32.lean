import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock32

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput32Readback :
    inputWitnessCheck (groupsInWindow 32 32) 32 32 inputs32 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
