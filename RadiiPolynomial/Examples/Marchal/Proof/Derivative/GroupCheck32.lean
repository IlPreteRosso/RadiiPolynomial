import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients32 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 4 .identity (.state 9)))

def group32 : MultiplierTable :=
  ⟨4, .identity, .state 9, 210, 60,
    2^321, groupCoefficients32, include_str "../../data/replay/derivative/multipliers/9-4-none-x.modes"⟩

theorem group32_geometry : geometryCheck group32 := by native_decide

theorem group32_modes : modeBudgetCheck group32 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
