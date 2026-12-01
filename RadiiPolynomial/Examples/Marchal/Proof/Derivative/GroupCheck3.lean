import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients3 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.state 2)))

def group3 : MultiplierTable :=
  ⟨9, .identity, .state 2, 0, 0,
    2^0, groupCoefficients3, include_str "../../data/replay/derivative/multipliers/2-9-none-x.modes"⟩

theorem group3_geometry : geometryCheck group3 := by native_decide

theorem group3_modes : modeBudgetCheck group3 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
