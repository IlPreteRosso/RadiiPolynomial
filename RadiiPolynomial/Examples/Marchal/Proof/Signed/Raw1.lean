import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable1 : Array (ℤ×ℤ) :=
  let r := raw 1
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 1)

theorem rawCheck1 : rowCheck 1 rawTable1 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
