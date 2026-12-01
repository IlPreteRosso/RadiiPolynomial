import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleResidual

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

def rowLevel (i : Nat) := i/603
def rowComp (i : Nat) := i%3

def linearEntry (j l : Nat) : Int := match j,l with
  | 0,0 => 60 | 0,1 => -60 | 1,0 => -168 | 1,1 => 6 | 2,2 => 16 | _,_ => 0

/-- Integer matrix of the exact finite Jacobian, scaled by 6·2^80. -/
def jacEntry (v : Array GI) (g : Array Gauge) (i j : Nat) : GI := Id.run do
  let s : GI := (scale:GI)
  if i≥1206 then
    let a:=g[i-1206]!
    let p:=if j=a.left then a.twice else 0
    let b:GI:=⟨a.twice.re,-a.twice.im⟩
    return 3*s*(p+(if j=a.right then b else 0))
  let n:=rowLevel i
  let h:=rowComp i
  let k:=headK i
  if j=1206 then return (⟨0,6*k⟩:GI)*fieldAt v n h k
  if j=1207 then return (6*(n:GI))*fieldAt v n h k
  let nl:=rowLevel j
  let l:=rowComp j
  let m:=headK j
  let mut z:=if k=m && n=nl then (linearEntry h l : GI)*s else 0
  if i=j then z:= z + (⟨6*n*(exponent v),6*k*(frequency v)⟩:GI)
  if nl≤n then
    if h=1 && l=0 then z:=z+6*fieldAt v (n-nl) 2 (k-m)
    if h=1 && l=2 then z:=z+6*fieldAt v (n-nl) 0 (k-m)
    if h=2 && l=0 then z:=z-6*fieldAt v (n-nl) 1 (k-m)
    if h=2 && l=1 then z:=z-6*fieldAt v (n-nl) 0 (k-m)
  return z

def jacDen : Nat := 6*scale

def jacColumn (v : Array GI) (g : Array Gauge) (j : Nat) : Array GI :=
  Array.ofFn fun i : Fin dim => jacEntry v g i.val j

def nonzeroIndices (x : Array GI) :=
  (List.range x.size).filter fun i => decide (coord x i ≠ 0)

def delta (j : Nat) : Array GI :=
  (Array.replicate dim 0).set! j (-(inverseDen*jacDen:Nat):GI)

def defectColumn (A : Array (List Entry)) (v : Array GI) (g : Array Gauge) (j : Nat) : Array GI :=
  let col:=jacColumn v g j
  applyColumns A col (nonzeroIndices col) (delta j)

def defectMass (A : Array (List Entry)) (v : Array GI) (g : Array Gauge) (w : Array Nat) (j : Nat) : Nat :=
  let e:=defectColumn A v g j
  ((List.finRange dim).map fun i =>
    let z:=coord e i.val
    w[i.val]!*(z.re.natAbs+z.im.natAbs)).sum

def weightDown (k : Int) : Nat := (massGrid*103^k.natAbs)/100^k.natAbs
def rawDefectCheck (o : Label) (start count : Nat) : Bool :=
  let cols:=packetColumns dim (chunks o)
  let v:=center o
  let g:=gauges o
  let w:=Array.ofFn fun j : Fin dim => weightUp (headK j.val)
  (List.range' start count).all fun j =>
    decide (defectMass cols v g w j * 1000 ≤ weightDown (headK j)*inverseDen*jacDen)

def entryBudget (o : Label) (j : Nat) : Prop :=
  let w:=Array.ofFn fun i : Fin dim => weightUp (headK i.val)
  defectMass (packetColumns dim (chunks o)) (center o) (gauges o) w j * 1000 ≤
    weightDown (headK j)*inverseDen*jacDen

theorem extract_entry (o : Label) {start count j : Nat}
    (h : rawDefectCheck o start count = true) (lo : start ≤ j) (hi : j<start+count) :
    entryBudget o j := by
  have hj : j ∈ List.range' start count := by simp [List.mem_range'_1,lo,hi]
  unfold entryBudget
  exact of_decide_eq_true ((List.all_eq_true.mp h) j hj)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
