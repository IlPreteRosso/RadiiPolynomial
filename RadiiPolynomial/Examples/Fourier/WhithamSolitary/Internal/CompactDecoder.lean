import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact

private def hexDigit (b : UInt8) : Option Nat :=
  let x := b.toNat
  if 48 ≤ x ∧ x ≤ 57 then some (x-48)
  else if 97 ≤ x ∧ x ≤ 102 then some (x-87)
  else none

/-- Decode lowercase hexadecimal, rejecting incomplete or invalid bytes. -/
def hexBytes (s : String) : Option ByteArray := Id.run do
  let a := s.toUTF8
  if a.size % 2 != 0 then return none
  let mut out := ByteArray.empty
  for i in [:a.size/2] do
    let some hi := hexDigit a[2*i]! | return none
    let some lo := hexDigit a[2*i+1]! | return none
    out := out.push (UInt8.ofNat (16*hi+lo))
  return some out

/-- Little-endian base-128 unsigned integer; fuel bounds byte consumption. -/
def readUnsigned (a : ByteArray) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel+1, pos, value, place =>
    if pos < a.size then
      let b := a[pos]!.toNat
      let value' := value + (b % 128)*place
      if b < 128 then some (value',pos+1)
      else readUnsigned a fuel (pos+1) value' (128*place)
    else none

def unzigzag (u : Nat) : Int :=
  if u % 2 = 0 then (u/2 : Nat) else -((u/2 : Nat) : Int)-1

def readSigned (a : ByteArray) (pos : Nat) : Option (Int × Nat) := do
  let (u,pos') ← readUnsigned a (a.size-pos) pos 0 1
  return (unzigzag u,pos')

structure Cursor where
  pos : Nat := 0
  zeros : Nat := 0
  deriving Inhabited, Repr

/-- A zero token is followed by a strictly positive run length, also zigzag encoded. -/
def nextDelta (a : ByteArray) (c : Cursor) : Option (Int × Cursor) := do
  if c.zeros > 0 then return (0,⟨c.pos,c.zeros-1⟩)
  let (x,pos) ← readSigned a c.pos
  if x != 0 then return (x,⟨pos,0⟩)
  let (count,pos') ← readSigned a pos
  if count ≤ 0 then none else some (0,⟨pos',count.toNat-1⟩)

/-- Diagonals run from top right to bottom left. Within each diagonal, both
indices increase. The running value restarts at zero on each diagonal.
The output array has the usual column-major index i + rows*j. -/
def decodeBytes (rows cols : Nat) (a : ByteArray) : Option (Array Int) := Id.run do
  let mut c : Cursor := {}
  let mut out : Array Int := Array.replicate (rows*cols) 0
  for diagonal in [:rows+cols-1] do
    let i₀ := diagonal-(cols-1)
    let j₀ := cols-1-diagonal
    let len := min (rows-i₀) (cols-j₀)
    let mut previous : Int := 0
    for t in [:len] do
      let some (delta,c') := nextDelta a c | return none
      c := c'
      previous := previous+delta
      let index := (i₀+t)+rows*(j₀+t)
      if index ≥ out.size then return none
      out := out.set! index previous
  if c.pos = a.size ∧ c.zeros = 0 then return some out
  return none

def decode (rows cols : Nat) (s : String) : Option (Array Int) := do
  let bytes ← hexBytes s
  decodeBytes rows cols bytes

def gridDen : Nat := 2^32

/-- A single rational matrix view of the decoded integer operands. -/
def matrix (a : Array Int) (rows cols : Nat) (i : Fin rows) (j : Fin cols) : Rat :=
  (a[i.val+rows*j.val]! : Rat)/(gridDen : Rat)

theorem matrix_entry (a : Array Int) (rows cols : Nat) (i : Fin rows) (j : Fin cols) :
    matrix a rows cols i j = (a[i.val+rows*j.val]! : Rat)/(2^32 : Rat) := by
  simp only [matrix,gridDen,Nat.cast_pow,Nat.cast_ofNat]

theorem column_major_in_bounds (rows cols : Nat) (i : Fin rows) (j : Fin cols) :
    i.val+rows*j.val < rows*cols := by
  have hi := Nat.add_lt_add_right i.isLt (rows*j.val)
  have hj := Nat.mul_le_mul_left rows (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ] at hj
  omega

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact
