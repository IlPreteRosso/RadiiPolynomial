import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock320

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput320Readback :
    inputWitnessCheck (groupsInWindow 320 32) 320 32 inputs320 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
