import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients12 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 4 .identity (.delay 2 4)))

def group12 : MultiplierTable :=
  ⟨4, .identity, .delay 2 4, 210, 60,
    2^240, groupCoefficients12, include_str "../../data/replay/derivative/multipliers/4-4-none-d2.modes"⟩

theorem group12_geometry : geometryCheck group12 := by native_decide

theorem group12_modes : modeBudgetCheck group12 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
