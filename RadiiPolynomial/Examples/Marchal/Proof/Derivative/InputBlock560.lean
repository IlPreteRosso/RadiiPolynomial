import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock560

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput560Readback :
    inputWitnessCheck (groupsInWindow 560 6) 560 6 inputs560 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
