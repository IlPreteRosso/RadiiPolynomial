import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients15 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 0 .atZero (.state 5)))

def group15 : MultiplierTable :=
  ⟨0, .atZero, .state 5, 0, 0,
    2^0, groupCoefficients15, include_str "../../data/replay/derivative/multipliers/5-0-value-x.modes"⟩

theorem group15_geometry : geometryCheck group15 := by native_decide

theorem group15_modes : modeBudgetCheck group15 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
