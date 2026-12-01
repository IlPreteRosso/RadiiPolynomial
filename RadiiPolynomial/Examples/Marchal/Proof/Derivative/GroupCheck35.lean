import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients35 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 9 .identity (.state 9)))

def group35 : MultiplierTable :=
  ⟨9, .identity, .state 9, 280, 100,
    2^562, groupCoefficients35, include_str "../../data/replay/derivative/multipliers/9-9-none-x.modes"⟩

theorem group35_geometry : geometryCheck group35 := by native_decide

theorem group35_modes : modeBudgetCheck group35 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
