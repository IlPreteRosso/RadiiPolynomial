import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.WitnessData
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Numbers
import Mathlib.Data.Rat.Floor
import RadiiPolynomial.Certification.Arithmetic.PackedPolynomial

/-! Reconstruct the signed raw residual and finite preconditioned rows using
exact integer polynomials. A Laurent offset handles signed coordinates and
the radices 149 and 197 prevent coefficient collisions from mixed axes. -/
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation

open RadiiPolynomial.PackedPolynomial
open scoped Polynomial

def scale : ℤ := 2^56
def piSquareNum : ℤ := 711179947248643885
def rawDenom : ℤ := 640 * scale^3

def snap (q : ℚ) : ℤ := ⌊q * (scale : ℚ) + 1/2⌋

def centerInt (k n m : ℤ) : ℤ := snap (centerCoefficient k.natAbs n.natAbs m.natAbs)
def inverseInt (i j : ℕ) (n m : ℤ) : ℤ := snap (inverseCoefficient i j n.natAbs m.natAbs)

def rawSlot (k n m : ℕ) : ℕ := n + 149*(m + 149*k)

def rawCoords (i : ℕ) : ℕ × ℕ × ℕ :=
  (i/(149*149), i%149, (i/149)%149)

def headSlot (n m : ℕ) : ℕ := n + 197*m

def tableExpr (a : Array ℤ) : Expr := table a 0 (Nat.log2 a.size + 1)

def centerArray : Array ℤ :=
  Array.ofFn fun i : Fin (rawSlot 40 48 48 + 1) =>
    let (k,n,m) := rawCoords i
    if n ≤ 48 ∧ m ≤ 48 then centerInt ((k:Int)-20) ((n:Int)-24) ((m:Int)-24) else 0

def lapArray : Array ℤ :=
  Array.ofFn fun i : Fin (rawSlot 80 98 98 + 1) =>
    let (k,n,m) := rawCoords i
    let kk : ℤ := (k : ℤ)-60
    Int.neg (piSquareNum * kk^2 * centerInt kk ((n:Int)-74) ((m:Int)-74) * 640 * scale)

def betaArray : Array ℤ :=
  Array.ofFn fun i : Fin (rawSlot 0 3 4 + 1) =>
    let (_,n,m) := rawCoords i
    if n = 2 then
      if m = 2 then 1300 else if m = 0 ∨ m = 4 then 6 else 0
    else if n = 1 ∨ n = 3 then
      if m = 2 then -6 else if m = 0 ∨ m = 4 then 3 else 0
    else 0

def scalar (x : ℤ) (e : Expr) : Expr := (.const x : Expr).mul e

def rawFormula : Expr :=
  let u := tableExpr centerArray
  let cLow := Expr.shift (rawSlot 60 72 71) (.const (-(scale^3)))
  let cHigh := Expr.shift (rawSlot 60 72 73) (.const (-(scale^3)))
  let v := (.shift (rawSlot 40 48 48) (scalar (20*scale^2) u) : Expr).add
    ((scalar (-20) ((u.mul u).mul u)).add (cLow.add cHigh))
  (tableExpr lapArray).add ((tableExpr betaArray).mul v)


def rawReduced := WitnessData.read (eval% (WitnessData.cube rawFormula 320 149 121 : String))

def rawCoeff (k n m : ℤ) : ℤ :=
  if k.natAbs ≤ 60 ∧ n.natAbs ≤ 74 ∧ m.natAbs ≤ 74 then
    rawReduced[((k.natAbs*75 + m.natAbs)*75 + n.natAbs)]!
  else 0

def rawArray : Array ℤ :=
  Array.ofFn fun i : Fin (121*149*149) =>
    let (k,n,m) := rawCoords i
    rawCoeff ((k:Int)-60) ((n:Int)-74) ((m:Int)-74)

def rawDifference : Expr := rawFormula.add (scalar (-1) (tableExpr rawArray))

def headInput (i j : ℕ) : Array ℤ :=
  Array.ofFn fun k : Fin (headSlot 48 48 + 1) =>
    inverseInt i j (((k.val % 197 : ℕ) : ℤ) - 24) (((k.val / 197 : ℕ) : ℤ)-24)

def headRaw (j : ℕ) : Array ℤ :=
  Array.ofFn fun k : Fin (headSlot 148 148 + 1) =>
    rawCoeff j (((k.val%197 : ℕ) : ℤ)-74) (((k.val/197 : ℕ) : ℤ)-74)

def headFormula (i : ℕ) : Expr :=
  (List.range 21).foldl (fun e j => e.add ((tableExpr (headInput i j)).mul (tableExpr (headRaw j)))) (.const 0)


def headReduced := WitnessData.read (eval% (WitnessData.planes headFormula 320 197 21 : String))

def headCoeff (i : ℕ) (n m : ℤ) : ℤ :=
  if i ≤ 20 ∧ n.natAbs ≤ 98 ∧ m.natAbs ≤ 98 then
    headReduced[((i*99 + m.natAbs)*99 + n.natAbs)]!
  else 0

def headArray (i : ℕ) : Array ℤ :=
  Array.ofFn fun k : Fin (197*197) =>
    headCoeff i (((k.val%197 : ℕ) : ℤ)-98) (((k.val/197 : ℕ) : ℤ)-98)

def headDifference (i : ℕ) : Expr := (headFormula i).add (scalar (-1) (tableExpr (headArray i)))

private def valid (bits : ℕ) (e : Expr) : Bool :=
  decide (e.sizeBound < (2:ℤ)^bits) && e.packed bits == 0

private theorem valid_sound (bits : ℕ) (e : Expr) (h : valid bits e = true) : e.poly = 0 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact e.zero_of_check bits h.1 h.2

theorem raw_checked : valid 320 rawDifference = true := by native_decide

theorem head_checked : ∀ i : Fin 21, valid 320 (headDifference i) = true := by native_decide

theorem raw_polynomial_identity : rawDifference.poly = 0 := valid_sound _ _ raw_checked
theorem head_polynomial_identity (i : Fin 21) : (headDifference i).poly = 0 :=
  valid_sound _ _ (head_checked i)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
