import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock448

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput448Readback :
    inputWitnessCheck (groupsInWindow 448 16) 448 16 inputs448 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
