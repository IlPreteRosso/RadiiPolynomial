import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients6 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.delay 1 3)))

def group6 : MultiplierTable :=
  ⟨3, .identity, .delay 1 3, 210, 60,
    2^240, groupCoefficients6, include_str "../../data/replay/derivative/multipliers/3-3-none-d1.modes"⟩

theorem group6_geometry : geometryCheck group6 := by native_decide

theorem group6_modes : modeBudgetCheck group6 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
