import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.PrintedData
import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.Legendre

/-!
# The even Laurent interpretation of Table 1

The two proofs use the same generator, center, input and multiplier. Their
definitions are independent of either numerical verification.
-/

noncomputable section
namespace ChaosSquareRoot
open RadiiPolynomial

/-- The radius one satisfies `1 ≤ ν`. -/
scoped instance factOneLeOne : Fact (1 ≤ ((1 : PosReal) : ℝ)) := ⟨le_rfl⟩

/-- The bilateral Chebyshev algebra at radius one. -/
abbrev Laurent := l1Chebyshev (1 : PosReal)
/-- Its even subalgebra. -/
abbrev EvenLaurent := l1Chebyshev.symmetricSubalgebra (1 : PosReal)

/-- Rational scalars act through `ℝ`. -/
scoped instance algebraRatLaurent : Algebra ℚ Laurent :=
  Algebra.compHom Laurent (algebraMap ℚ ℝ)
/-- Rational scalars act through `ℝ`. -/
scoped instance algebraRatEvenLaurent : Algebra ℚ EvenLaurent :=
  Algebra.compHom EvenLaurent (algebraMap ℚ ℝ)

/-- The even Laurent generator `(z + z⁻¹) / 2`. -/
abbrev evenGenerator : EvenLaurent := CrossGeometry.joukowskiGenSymm 1

/-- The center of Table 1 at the even Laurent generator. -/
def center : EvenLaurent := sourceCenter evenGenerator
/-- The approximate inverse of Table 1 at the even Laurent generator. -/
def inverse : EvenLaurent := sourceInverse evenGenerator
/-- The input `2 − P₁ − P₅ / 2` at the even Laurent generator. -/
def input : EvenLaurent := sourceInput evenGenerator

/-- The even Laurent algebra is complete in the inherited norm. -/
scoped instance completeSpaceEvenLaurent : CompleteSpace EvenLaurent :=
  CrossGeometry.completeSpace_symmetricSubalgebra 1

end ChaosSquareRoot
