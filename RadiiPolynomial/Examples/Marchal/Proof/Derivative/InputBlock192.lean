import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock192

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput192Readback :
    inputWitnessCheck (groupsInWindow 192 32) 192 32 inputs192 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
