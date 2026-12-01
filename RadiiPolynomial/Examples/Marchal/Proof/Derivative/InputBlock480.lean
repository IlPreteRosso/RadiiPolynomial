import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBlock480

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput480Readback :
    inputWitnessCheck (groupsInWindow 480 16) 480 16 inputs480 = true :=
  by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
