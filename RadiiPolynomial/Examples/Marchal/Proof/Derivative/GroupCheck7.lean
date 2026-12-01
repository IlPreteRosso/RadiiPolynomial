import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients7 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.delay 2 3)))

def group7 : MultiplierTable :=
  ⟨3, .identity, .delay 2 3, 210, 60,
    2^240, groupCoefficients7, include_str "../../data/replay/derivative/multipliers/3-3-none-d2.modes"⟩

theorem group7_geometry : geometryCheck group7 := by native_decide

theorem group7_modes : modeBudgetCheck group7 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
