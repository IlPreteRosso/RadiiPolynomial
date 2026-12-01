import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients9 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.delay 1 3)))

def group9 : MultiplierTable :=
  ⟨9, .identity, .delay 1 3, 280, 80,
    2^401, groupCoefficients9, include_str "../../data/replay/derivative/multipliers/3-9-none-d1.modes"⟩

theorem group9_geometry : geometryCheck group9 := by native_decide

theorem group9_modes : modeBudgetCheck group9 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
