import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients25 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.delay 1 7)))

def group25 : MultiplierTable :=
  ⟨9, .identity, .delay 1 7, 280, 80,
    2^401, groupCoefficients25, include_str "../../data/replay/derivative/multipliers/7-9-none-d1.modes"⟩

theorem group25_geometry : geometryCheck group25 := by native_decide

theorem group25_modes : modeBudgetCheck group25 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
