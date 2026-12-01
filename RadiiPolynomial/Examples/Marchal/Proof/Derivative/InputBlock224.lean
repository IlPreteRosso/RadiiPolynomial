import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock224

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput224Readback :
    inputWitnessCheck (groupsInWindow 224 32) 224 32 inputs224 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
