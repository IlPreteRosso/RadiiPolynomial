import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients5 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 2 .atZero (.delay 1 3)))

def group5 : MultiplierTable :=
  ⟨2, .atZero, .delay 1 3, 0, 60,
    2^321, groupCoefficients5, include_str "../../data/replay/derivative/multipliers/3-2-value-d1.modes"⟩

theorem group5_geometry : geometryCheck group5 := by native_decide

theorem group5_modes : modeBudgetCheck group5 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
