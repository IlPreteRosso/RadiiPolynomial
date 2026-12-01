import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients26 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 8 .identity (.state 8)))

def group26 : MultiplierTable :=
  ⟨8, .identity, .state 8, 0, 0,
    2^0, groupCoefficients26, include_str "../../data/replay/derivative/multipliers/8-8-none-x.modes"⟩

theorem group26_geometry : geometryCheck group26 := by native_decide

theorem group26_modes : modeBudgetCheck group26 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
