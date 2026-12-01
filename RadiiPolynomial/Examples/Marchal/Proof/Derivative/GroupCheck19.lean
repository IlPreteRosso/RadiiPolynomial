import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients19 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.delay 1 5)))

def group19 : MultiplierTable :=
  ⟨9, .identity, .delay 1 5, 280, 100,
    2^481, groupCoefficients19, include_str "../../data/replay/derivative/multipliers/5-9-none-d1.modes"⟩

theorem group19_geometry : geometryCheck group19 := by native_decide

theorem group19_modes : modeBudgetCheck group19 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
