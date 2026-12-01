import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients27 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.delay 1 8)))

def group27 : MultiplierTable :=
  ⟨9, .identity, .delay 1 8, 280, 100,
    2^481, groupCoefficients27, include_str "../../data/replay/derivative/multipliers/8-9-none-d1.modes"⟩

theorem group27_geometry : geometryCheck group27 := by native_decide

theorem group27_modes : modeBudgetCheck group27 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
