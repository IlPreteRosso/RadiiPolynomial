import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients23 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.state 7)))

def group23 : MultiplierTable :=
  ⟨3, .identity, .state 7, 0, 1,
    2^2, groupCoefficients23, include_str "../../data/replay/derivative/multipliers/7-3-none-x.modes"⟩

theorem group23_geometry : geometryCheck group23 := by native_decide

theorem group23_modes : modeBudgetCheck group23 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
