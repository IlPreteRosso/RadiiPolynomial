import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients16 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 2 .atZero (.delay 1 5)))

def group16 : MultiplierTable :=
  ⟨2, .atZero, .delay 1 5, 0, 80,
    2^401, groupCoefficients16, include_str "../../data/replay/derivative/multipliers/5-2-value-d1.modes"⟩

theorem group16_geometry : geometryCheck group16 := by native_decide

theorem group16_modes : modeBudgetCheck group16 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
