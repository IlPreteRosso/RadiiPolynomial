import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

opaque rawTable7 : Array (ℤ×ℤ) :=
  let r := raw 7
  RadiiPolynomial.Examples.Marchal.Internal.Archive.unpackPair (address (2*r.k) (2*r.n)+1) (rawNumerator 7)

theorem rawCheck7 : rowCheck 7 rawTable7 := by
  native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
