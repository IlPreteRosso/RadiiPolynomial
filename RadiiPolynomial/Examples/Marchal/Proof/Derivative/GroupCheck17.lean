import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients17 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 5 .identity (.delay 1 5)))

def group17 : MultiplierTable :=
  ⟨5, .identity, .delay 1 5, 210, 60,
    2^240, groupCoefficients17, include_str "../../data/replay/derivative/multipliers/5-5-none-d1.modes"⟩

theorem group17_geometry : geometryCheck group17 := by native_decide

theorem group17_modes : modeBudgetCheck group17 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
