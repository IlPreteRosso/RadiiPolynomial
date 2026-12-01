import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock512

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput512Readback :
    inputWitnessCheck (groupsInWindow 512 16) 512 16 inputs512 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
