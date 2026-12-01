import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock416

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput416Readback :
    inputWitnessCheck (groupsInWindow 416 16) 416 16 inputs416 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
