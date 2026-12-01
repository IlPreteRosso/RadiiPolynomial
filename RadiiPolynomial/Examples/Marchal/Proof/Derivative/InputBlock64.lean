import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock64

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput64Readback :
    inputWitnessCheck (groupsInWindow 64 32) 64 32 inputs64 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
