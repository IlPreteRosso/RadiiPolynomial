import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients30 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.state 9)))

def group30 : MultiplierTable :=
  ⟨3, .identity, .state 9, 210, 60,
    2^321, groupCoefficients30, include_str "../../data/replay/derivative/multipliers/9-3-none-x.modes"⟩

theorem group30_geometry : geometryCheck group30 := by native_decide

theorem group30_modes : modeBudgetCheck group30 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
