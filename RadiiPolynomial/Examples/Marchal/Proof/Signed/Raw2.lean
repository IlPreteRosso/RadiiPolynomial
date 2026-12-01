import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable2 : Array (ℤ×ℤ) :=
  let r := raw 2
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 2)

theorem rawCheck2 : rowCheck 2 rawTable2 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
