import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients18 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 5 .identity (.delay 2 5)))

def group18 : MultiplierTable :=
  ⟨5, .identity, .delay 2 5, 210, 60,
    2^240, groupCoefficients18, include_str "../../data/replay/derivative/multipliers/5-5-none-d2.modes"⟩

theorem group18_geometry : geometryCheck group18 := by native_decide

theorem group18_modes : modeBudgetCheck group18 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
