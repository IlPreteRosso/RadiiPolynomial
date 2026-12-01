import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients31 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 4 .identity (.reflected 9)))

def group31 : MultiplierTable :=
  ⟨4, .identity, .reflected 9, 210, 60,
    2^321, groupCoefficients31, include_str "../../data/replay/derivative/multipliers/9-4-none-ref.modes"⟩

theorem group31_geometry : geometryCheck group31 := by native_decide

theorem group31_modes : modeBudgetCheck group31 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
