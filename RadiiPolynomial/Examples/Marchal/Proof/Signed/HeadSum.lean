import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head0
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head1
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head2
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head3
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head4
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head5
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head6
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head7
import RadiiPolynomial.Examples.Marchal.Proof.Signed.Head8

set_option exponentiation.threshold 1024
namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

abbrev headDen : ℕ := commonDenom*scaleNat*headWeightDenom
def totalHead : ℕ :=
  headGroupNumerator 0 32 outputTable0
    + headGroupNumerator 32 32 outputTable1
    + headGroupNumerator 64 32 outputTable2
    + headGroupNumerator 96 32 outputTable3
    + headGroupNumerator 128 32 outputTable4
    + headGroupNumerator 160 32 outputTable5
    + headGroupNumerator 192 32 outputTable6
    + headGroupNumerator 224 32 outputTable7
    + headGroupNumerator 256 30 outputTable8
theorem headArithTotal : totalHead * 10^15 ≤ 7860549 * headDen := by
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add headArith0 headArith1) headArith2) headArith3)
    headArith4) headArith5) headArith6) headArith7) headArith8
  simpa only [totalHead, headDen, ← Nat.add_mul] using h

end RadiiPolynomial.Examples.Marchal.Internal.Residual
