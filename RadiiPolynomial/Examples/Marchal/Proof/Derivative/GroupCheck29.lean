import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients29 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 3 .identity (.reflected 9)))

def group29 : MultiplierTable :=
  ⟨3, .identity, .reflected 9, 210, 60,
    2^321, groupCoefficients29, include_str "../../data/replay/derivative/multipliers/9-3-none-ref.modes"⟩

theorem group29_geometry : geometryCheck group29 := by native_decide

theorem group29_modes : modeBudgetCheck group29 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
