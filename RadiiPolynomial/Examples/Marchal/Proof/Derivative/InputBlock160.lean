import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock160

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput160Readback :
    inputWitnessCheck (groupsInWindow 160 32) 160 32 inputs160 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
