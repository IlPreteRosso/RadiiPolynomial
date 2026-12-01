import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients8 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.state 3)))

def group8 : MultiplierTable :=
  ⟨3, .identity, .state 3, 0, 2,
    2^4, groupCoefficients8, include_str "../../data/replay/derivative/multipliers/3-3-none-x.modes"⟩

theorem group8_geometry : geometryCheck group8 := by native_decide

theorem group8_modes : modeBudgetCheck group8 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
