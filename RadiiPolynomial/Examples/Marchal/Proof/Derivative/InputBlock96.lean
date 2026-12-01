import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock96

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput96Readback :
    inputWitnessCheck (groupsInWindow 96 32) 96 32 inputs96 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
