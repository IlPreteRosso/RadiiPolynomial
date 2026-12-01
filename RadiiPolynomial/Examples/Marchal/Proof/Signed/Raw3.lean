import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable3 : Array (ℤ×ℤ) :=
  let r := raw 3
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 3)

theorem rawCheck3 : rowCheck 3 rawTable3 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
