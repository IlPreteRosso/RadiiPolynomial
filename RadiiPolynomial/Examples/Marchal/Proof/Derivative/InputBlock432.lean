import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock432

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput432Readback :
    inputWitnessCheck (groupsInWindow 432 16) 432 16 inputs432 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
