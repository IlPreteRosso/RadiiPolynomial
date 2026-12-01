import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients24 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 7 .identity (.state 7)))

def group24 : MultiplierTable :=
  ⟨7, .identity, .state 7, 0, 0,
    2^0, groupCoefficients24, include_str "../../data/replay/derivative/multipliers/7-7-none-x.modes"⟩

theorem group24_geometry : geometryCheck group24 := by native_decide

theorem group24_modes : modeBudgetCheck group24 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
