import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupData

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

opaque groupCoefficients33 : Array (ℤ×ℤ) :=
  (RadiiPolynomial.Examples.Marchal.Internal.Archive.rectCoefficients (groupRect 5 .identity (.reflected 9)))

def group33 : MultiplierTable :=
  ⟨5, .identity, .reflected 9, 210, 60,
    2^321, groupCoefficients33, include_str "../../data/replay/derivative/multipliers/9-5-none-ref.modes"⟩

theorem group33_geometry : geometryCheck group33 := by native_decide

theorem group33_modes : modeBudgetCheck group33 = true := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Validation
