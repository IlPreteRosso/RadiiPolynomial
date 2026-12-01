import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients13 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 4 .identity (.state 4)))

def group13 : MultiplierTable :=
  ⟨4, .identity, .state 4, 0, 2,
    2^4, groupCoefficients13, include_str "../../data/replay/derivative/multipliers/4-4-none-x.modes"⟩

theorem group13_geometry : geometryCheck group13 := by native_decide

theorem group13_modes : modeBudgetCheck group13 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
