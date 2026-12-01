import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients0 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 2 .atZero (.state 0)))

def group0 : MultiplierTable :=
  ⟨2, .atZero, .state 0, 0, 80,
    2^482, groupCoefficients0, include_str "../../data/replay/derivative/multipliers/0-2-value-x.modes"⟩

theorem group0_geometry : geometryCheck group0 := by native_decide

theorem group0_modes : modeBudgetCheck group0 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
