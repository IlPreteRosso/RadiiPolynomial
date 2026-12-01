import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients21 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 6 .identity (.state 6)))

def group21 : MultiplierTable :=
  ⟨6, .identity, .state 6, 0, 0,
    2^0, groupCoefficients21, include_str "../../data/replay/derivative/multipliers/6-6-none-x.modes"⟩

theorem group21_geometry : geometryCheck group21 := by native_decide

theorem group21_modes : modeBudgetCheck group21 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
