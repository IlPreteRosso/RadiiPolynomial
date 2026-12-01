import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients20 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 4 .identity (.state 6)))

def group20 : MultiplierTable :=
  ⟨4, .identity, .state 6, 0, 1,
    2^2, groupCoefficients20, include_str "../../data/replay/derivative/multipliers/6-4-none-x.modes"⟩

theorem group20_geometry : geometryCheck group20 := by native_decide

theorem group20_modes : modeBudgetCheck group20 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
