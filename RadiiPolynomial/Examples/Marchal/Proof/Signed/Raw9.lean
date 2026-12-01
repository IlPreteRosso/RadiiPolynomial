import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable9 : Array (ℤ×ℤ) :=
  let r := raw 9
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 9)

theorem rawCheck9 : rowCheck 9 rawTable9 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
