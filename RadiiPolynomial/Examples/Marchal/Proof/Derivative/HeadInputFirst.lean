import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadFirst

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem headInput0Readback :
    inputWitnessCheck (groupsInWindow 0 32) 0 32 firstNearTable = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
