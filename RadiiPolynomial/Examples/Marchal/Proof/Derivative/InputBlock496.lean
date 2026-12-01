import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock496

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput496Readback :
    inputWitnessCheck (groupsInWindow 496 16) 496 16 inputs496 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
