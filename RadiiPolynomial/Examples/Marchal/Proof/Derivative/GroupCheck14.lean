import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients14 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.delay 1 4)))

def group14 : MultiplierTable :=
  ⟨9, .identity, .delay 1 4, 280, 80,
    2^401, groupCoefficients14, include_str "../../data/replay/derivative/multipliers/4-9-none-d1.modes"⟩

theorem group14_geometry : geometryCheck group14 := by native_decide

theorem group14_modes : modeBudgetCheck group14 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
