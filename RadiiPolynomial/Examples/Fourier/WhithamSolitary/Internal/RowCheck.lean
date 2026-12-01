import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadGrids
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentBridge
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolBounds

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.PackedPolynomial

def packDepth : Nat := 12
def packBits : Nat := 512
def rowAccuracy : WaveCase → Nat | .gravityCase => 1 | .capillaryCase => 10

/-- Candidate digits are regenerated from the actual operands. Correctness is
checked by the independent polynomial identity, not assumed from this routine. -/
def unpackSigned (z : Int) (bits count : Nat) : Array Int := Id.run do
  let B : Int := 2^bits
  let mut remaining := z
  let mut values := Array.mkEmpty count
  for _ in [:count] do
    let r := remaining % B
    let a := if B/2 ≤ r then r-B else r
    values := values.push a
    remaining := (remaining-a)/B
  return values

structure RowInputs where
  order : Nat
  uDen : Nat
  bDen : Nat
  accuracy : Nat
  even : Array Int
  evenPacked : Int
  matrixNums : Array Int
  alphaBox : GridBox
  headBoxes : Array GridBox

@[irreducible] def prepared (w : WaveCase) : RowInputs :=
  let N := w.data.order
  let u := centerNums w
  let even := evenTable N u
  ⟨N,w.ud,w.bd,rowAccuracy w,even,(table even 0 packDepth).packed packBits,
    w.matrixNums,symbolAlpha w,symbolHead w⟩

def inputRow (d : RowInputs) (i : Nat) : Array Int :=
  Array.ofFn fun k : Fin (d.order+1) => d.matrixNums[i+(d.order+1)*k.val]!

def powerRow (a : Array Int) : Array Int := a.mapIdx fun k z => (k:Int)^2*z

structure RowProducts where
  a0 : Array Int
  a2 : Array Int
  c0 : Array Int
  c2 : Array Int

def products (d : RowInputs) (i : Nat) : RowProducts :=
  let a0 := inputRow d i
  let a2 := powerRow a0
  let c0 := unpackSigned ((table a0 0 packDepth).packed packBits*d.evenPacked) packBits (3*d.order+1)
  let c2 := unpackSigned ((table a2 0 packDepth).packed packBits*d.evenPacked) packBits (3*d.order+1)
  ⟨a0,a2,c0,c2⟩

def entryCheck (d : RowInputs) (r : RowProducts) (i j : Nat) : Bool :=
  let q := ((if i=j then (d.bDen:Int) else 0)-r.a0[j]!)*(d.uDen:Int)
  let p0 := momentNumerator d.order r.c0 j
  let p2 := momentNumerator d.order r.c2 j
  let h := d.headBoxes[j]!
  entryCornerOK q p0 p2 ((d.bDen*d.uDen:Nat):Int) ((d.accuracy*(d.order+1):Nat):Int)
    d.alphaBox.lo d.alphaBox.hi h.lo h.hi

def rowCheck (d : RowInputs) (i : Nat) : Bool :=
  if i ≤ d.order then
    let r := products d i
    checkedRow r.a0 d.even r.c0 packDepth packBits &&
    checkedRow r.a2 d.even r.c2 packDepth packBits &&
    (List.range (d.order+1)).all (entryCheck d r i)
  else false

def rowsCheck (w : WaveCase) (start count : Nat) : Bool :=
  let d := prepared w
  (List.range' start count).all (rowCheck d)

theorem rowCheck_from_block (w : WaveCase) (start count i : Nat)
    (h : rowsCheck w start count = true) (hlo : start ≤ i) (hhi : i<start+count) :
    rowCheck (prepared w) i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo,hhi⟩)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
