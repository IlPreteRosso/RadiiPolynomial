import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable0 : Array (ℤ×ℤ) :=
  let r := raw 0
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 0)

theorem rawCheck0 : rowCheck 0 rawTable0 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
