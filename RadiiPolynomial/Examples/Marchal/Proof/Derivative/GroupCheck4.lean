import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients4 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 1 .average (.state 3)))

def group4 : MultiplierTable :=
  ⟨1, .average, .state 3, 0, 0,
    2^0, groupCoefficients4, include_str "../../data/replay/derivative/multipliers/3-1-mean-x.modes"⟩

theorem group4_geometry : geometryCheck group4 := by native_decide

theorem group4_modes : modeBudgetCheck group4 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
