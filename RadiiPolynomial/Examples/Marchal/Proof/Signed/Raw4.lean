import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable4 : Array (ℤ×ℤ) :=
  let r := raw 4
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 4)

theorem rawCheck4 : rowCheck 4 rawTable4 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
