import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailMomentData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolBounds
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailBound
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

/-- Integer arrays at modes -2N,...,2N for W*(r^t U), on one exact grid. -/
structure TailPacket where
  N : ℕ
  wd : ℕ
  ud : ℕ
  weight : Array ℤ
  c0 : Array ℤ
  c1 : Array ℤ
  c2 : Array ℤ
  alphaI : GridBox
  headI : Array GridBox

def tailPacket (w : WaveCase) : TailPacket :=
  ⟨w.data.order,weightDen w,w.ud,weightData w,(momentData w 0).coeff,(momentData w 1).coeff,
    (momentData w 2).coeff,symbolAlpha w,symbolHead w⟩

def TailPacket.den (p : TailPacket) := p.wd*p.ud
def TailPacket.get (p : TailPacket) (c : Array ℤ) (m : ℤ) :=
  if m.natAbs≤2*p.N then c[(m+2*p.N).toNat]?.getD 0 else 0

def TailPacket.leadNum (p : TailPacket) (bn bd : ℤ) (m : ℤ) : ℤ :=
  (if m=0 then bd*(p.den:ℤ) else 0) - bd*(p.ud:ℤ)*rawMode p.N p.weight m +
    2*bn*p.get p.c0 m

def bNumerator : WaveCase → ℤ | .gravityCase => 10 | .capillaryCase => 0
def bDenominator : WaveCase → ℤ | .gravityCase => 11 | .capillaryCase => 1
def circleCap : WaveCase → ℚ | .gravityCase => 100/737 | .capillaryCase => 5/29
def invCap : WaveCase → ℚ | .gravityCase => 70/67 | .capillaryCase => 5/29
def qqCap : WaveCase → ℚ | .gravityCase => 704/10000 | .capillaryCase => 1109/10000

def TailPacket.intMass (p : TailPacket) (f : ℤ → ℤ) : ℕ :=
  ((List.range (4*p.N+1)).map (fun (i : ℕ) => (f ((i:ℤ)-2*p.N)).natAbs)).sum

def qqNumber (w : WaveCase) (p : TailPacket) : ℚ :=
  let n := (p.N:ℚ)+1
  let d := (p.den:ℚ)
  let bn:=bNumerator w
  let bd:=bDenominator w
  let lead:=(p.intMass (p.leadNum bn bd):ℚ)/(bd*d)
  let m0:=(p.intMass (p.get p.c0):ℚ)/d
  let m1:=(p.intMass (p.get p.c1):ℚ)/d
  let m2:=(p.intMass (p.get p.c2):ℚ)/d
  lead+2*(m0*circleCap w + m1*(2*invCap w/n) + m2*(invCap w/n^2))

theorem checked_tail_masses (w : WaveCase) : qqNumber w (tailPacket w)≤qqCap w := by
  cases w <;> native_decide

-- For each positive output and nonnegative input, fold the two input copies
-- before enclosing the signed entry. The zero input has only one copy.
def boundaryNumerators (p : TailPacket) (i j : ℕ) : ℤ × ℤ × ℤ := Id.run do
  let m:=(i:ℤ)-j
  let l:=(i:ℤ)+j
  let cw:=rawMode p.N p.weight m + (if j=0 then 0 else rawMode p.N p.weight l)
  let c0:=p.get p.c0 m + (if j=0 then 0 else p.get p.c0 l)
  let c1:=p.get p.c1 m - (if j=0 then 0 else p.get p.c1 l)
  let c2:=p.get p.c2 m + (if j=0 then 0 else p.get p.c2 l)
  return (cw*(p.ud:ℤ),c0,(j:ℤ)^2*c0+2*(j:ℤ)*c1+c2)

def highRowCeil (p : TailPacket) (i j : ℕ) : ℕ := Id.run do
  let (q,b,k):=boundaryNumerators p i j
  let h:=p.headI[j]!
  let a:=p.alphaI
  let val:=fun (x y : ℤ) => (q*y+2*(symbolGrid*b+x*k)).natAbs
  let top:=max (max (val a.lo h.lo) (val a.hi h.lo)) (max (val a.lo h.hi) (val a.hi h.hi))
  let den:=p.den*min h.lo.natAbs h.hi.natAbs
  return (symbolGrid.toNat*top + den-1)/den

def boundaryColumn (p : TailPacket) (j : ℕ) : ℕ := Id.run do
  let mut sum:=0
  for n in [:(2*p.N)] do
    let i:=p.N+1+n
    let a:=highRowCeil p i j
    sum:=sum+a*a
  return if j=0 then 2*sum else sum

def boundaryBlock (w : WaveCase) (start count : ℕ) : ℕ := Id.run do
  let p:=tailPacket w
  let mut total := 0
  for j in [start:start+count] do total:=total+boundaryColumn p j
  return total

def qpCap : WaveCase → ℚ | .gravityCase => 183/10000 | .capillaryCase => 284/10000

theorem actual_symbol_signs (w : WaveCase) : ∀ j : Fin (w.data.order+1),
    (symbolHead w)[j.val]!.hi < 0 ∨ 0 < (symbolHead w)[j.val]!.lo := by
  have all : (let a:=symbolHead w; (List.finRange (w.data.order+1)).all fun j =>
    let b:=a[j.val]!;decide (b.hi<0 ∨ 0<b.lo))=true := by cases w <;> native_decide
  intro j
  exact of_decide_eq_true (List.all_eq_true.mp all j (by simp))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
