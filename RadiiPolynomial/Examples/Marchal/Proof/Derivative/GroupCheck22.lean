import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients22 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.delay 1 6)))

def group22 : MultiplierTable :=
  ⟨9, .identity, .delay 1 6, 280, 80,
    2^401, groupCoefficients22, include_str "../../data/replay/derivative/multipliers/6-9-none-d1.modes"⟩

theorem group22_geometry : geometryCheck group22 := by native_decide

theorem group22_modes : modeBudgetCheck group22 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
