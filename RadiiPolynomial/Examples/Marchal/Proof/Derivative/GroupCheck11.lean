import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients11 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 4 .identity (.delay 1 4)))

def group11 : MultiplierTable :=
  ⟨4, .identity, .delay 1 4, 210, 60,
    2^240, groupCoefficients11, include_str "../../data/replay/derivative/multipliers/4-4-none-d1.modes"⟩

theorem group11_geometry : geometryCheck group11 := by native_decide

theorem group11_modes : modeBudgetCheck group11 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
