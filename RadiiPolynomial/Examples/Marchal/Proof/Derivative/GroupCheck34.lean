import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients34 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 5 .identity (.state 9)))

def group34 : MultiplierTable :=
  ⟨5, .identity, .state 9, 210, 60,
    2^321, groupCoefficients34, include_str "../../data/replay/derivative/multipliers/9-5-none-x.modes"⟩

theorem group34_geometry : geometryCheck group34 := by native_decide

theorem group34_modes : modeBudgetCheck group34 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
