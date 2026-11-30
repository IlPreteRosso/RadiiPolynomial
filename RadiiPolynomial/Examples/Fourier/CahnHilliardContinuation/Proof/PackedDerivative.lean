import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedY

/-! The exact multiplier table of the snapped cubic derivative. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial.PackedPolynomial
open scoped Polynomial

def derivativeDenom : ℤ := 32*scale^2

def dSlot (k n m : ℕ) : ℕ := n+101*(m+101*k)
def dCoords (i : ℕ) : ℕ×ℕ×ℕ := (i/(101*101),i%101,i/101%101)

def dCenter : Array ℤ :=
  Array.ofFn fun i : Fin (dSlot 40 48 48+1) =>
    let (k,n,m) := dCoords i
    if n≤48 ∧ m≤48 then centerInt ((k:ℤ)-20) ((n:ℤ)-24) ((m:ℤ)-24) else 0

def dBeta : Array ℤ :=
  Array.ofFn fun i : Fin (dSlot 0 3 4+1) =>
    let (_,n,m) := dCoords i
    if n=2 then
      if m=2 then 1300 else if m=0 ∨ m=4 then 6 else 0
    else if n=1 ∨ n=3 then
      if m=2 then -6 else if m=0 ∨ m=4 then 3 else 0
    else 0

private def derivativeSource : Expr :=
  let c := tableExpr dCenter
  let a := (Expr.shift (dSlot 40 48 48) (.const (scale^2))).add (scalar (-3) (c.mul c))
  (tableExpr dBeta).mul a

def multiplierReduced : Array Int :=
  WitnessData.read (eval% (WitnessData.cube derivativeSource 256 101 81 : String))

def derivativeCoeff (k n m : ℤ) : ℤ :=
  if k.natAbs ≤ 40 ∧ n.natAbs ≤ 50 ∧ m.natAbs ≤ 50 then
    multiplierReduced[((k.natAbs*51+m.natAbs)*51+n.natAbs)]!
  else 0

def dArray : Array ℤ :=
  Array.ofFn fun i : Fin (81*101*101) =>
    let (k,n,m) := dCoords i
    derivativeCoeff ((k:ℤ)-40) ((n:ℤ)-50) ((m:ℤ)-50)

def dExpr : Expr :=
  let c := tableExpr dCenter
  let a := (Expr.shift (dSlot 40 48 48) (.const (scale^2))).add (scalar (-3) (c.mul c))
  ((tableExpr dBeta).mul a).add (scalar (-1) (tableExpr dArray))

private theorem dCheck : dExpr.sizeBound < (2:ℤ)^256 ∧ dExpr.packed 256 = 0 := by native_decide

theorem derivative_multiplier_identity : dExpr.poly = 0 :=
  dExpr.zero_of_check 256 dCheck.1 dCheck.2

def exceptions : List ℕ := [0,1,2,3,4,5,6,8]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
