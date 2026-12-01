import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients10 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 2 .atZero (.delay 1 4)))

def group10 : MultiplierTable :=
  ⟨2, .atZero, .delay 1 4, 0, 60,
    2^321, groupCoefficients10, include_str "../../data/replay/derivative/multipliers/4-2-value-d1.modes"⟩

theorem group10_geometry : geometryCheck group10 := by native_decide

theorem group10_modes : modeBudgetCheck group10 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
