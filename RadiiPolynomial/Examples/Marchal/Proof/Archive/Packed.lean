import RadiiPolynomial.Examples.Marchal.Proof.Signed.RawFormula

/-! Recover signed exact coefficient arrays from the already-checked packed
polynomial expressions. Divide at byte-aligned halves so that each large
integer participates in a logarithmic number of splitting levels. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Archive
open RadiiPolynomial.Examples.Marchal.Internal.Residual

def balancedLeaves (width : Nat) : Nat → Int → Array Int
  | 0, x => #[x]
  | height+1, x =>
    if x == 0 then Array.replicate (2^(height+1)) 0 else
    let cut := width * 2^height
    let carry := (x + ((1:Int) <<< (cut-1))) >>> cut
    let low := x - (carry <<< cut)
    balancedLeaves width height low ++ balancedLeaves width height carry

def unpackPackedPair (count : Nat) (e : Int×Int) : Array (Int×Int) :=
  let depth := Nat.log2 (count-1) + 1
  let a := balancedLeaves bits depth e.1
  let b := balancedLeaves bits depth e.2
  (a.zip b).extract 0 count

def unpackPair (count : Nat) (e : CExpr) : Array (Int×Int) :=
  unpackPackedPair count (e.re.packed bits,e.im.packed bits)

def rectCoefficients (r : Rect) : Array (Int×Int) :=
  unpackPair (address (2*r.k) (2*r.n)+1) r.val

end RadiiPolynomial.Examples.Marchal.Internal.Archive
