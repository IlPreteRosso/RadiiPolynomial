import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock288

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput288Readback :
    inputWitnessCheck (groupsInWindow 288 32) 288 32 inputs288 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
