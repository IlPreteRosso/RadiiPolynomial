import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock384

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput384Readback :
    inputWitnessCheck (groupsInWindow 384 32) 384 32 inputs384 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
