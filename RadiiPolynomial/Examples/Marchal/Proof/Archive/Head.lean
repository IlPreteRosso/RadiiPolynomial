import RadiiPolynomial.Examples.Marchal.Proof.Archive.Packed
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

/-! Recreate the signed finite returned polynomial before measuring its norm. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Archive
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def headRows (mat : Array (Int×Int)) (count : Nat) : Array (Int×Int) :=
  (List.range count).foldl
    (fun rows row => rows ++ unpackPackedPair 281 (packedHead mat row)) #[]

end RadiiPolynomial.Examples.Marchal.Internal.Archive
