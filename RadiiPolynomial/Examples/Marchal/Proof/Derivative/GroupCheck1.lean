import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients1 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.state 0)))

def group1 : MultiplierTable :=
  ⟨9, .identity, .state 0, 350, 100,
    2^562, groupCoefficients1, include_str "../../data/replay/derivative/multipliers/0-9-none-x.modes"⟩

theorem group1_geometry : geometryCheck group1 := by native_decide

theorem group1_modes : modeBudgetCheck group1 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
