import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients28 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 2 .atZero (.state 9)))

def group28 : MultiplierTable :=
  ⟨2, .atZero, .state 9, 0, 80,
    2^482, groupCoefficients28, include_str "../../data/replay/derivative/multipliers/9-2-value-x.modes"⟩

theorem group28_geometry : geometryCheck group28 := by native_decide

theorem group28_modes : modeBudgetCheck group28 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
