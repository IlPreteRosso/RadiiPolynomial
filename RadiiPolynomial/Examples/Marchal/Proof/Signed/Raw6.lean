import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable6 : Array (ℤ×ℤ) :=
  let r := raw 6
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 6)

theorem rawCheck6 : rowCheck 6 rawTable6 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
