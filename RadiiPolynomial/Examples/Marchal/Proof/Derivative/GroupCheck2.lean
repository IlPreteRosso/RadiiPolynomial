import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients2 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.state 1)))

def group2 : MultiplierTable :=
  ⟨3, .identity, .state 1, 0, 0,
    2^0, groupCoefficients2, include_str "../../data/replay/derivative/multipliers/1-3-none-x.modes"⟩

theorem group2_geometry : geometryCheck group2 := by native_decide

theorem group2_modes : modeBudgetCheck group2 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
