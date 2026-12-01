import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.StoredJets

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ReferenceCharts

import Mathlib.Data.Rat.Floor

/-! Outward-rounded signed arithmetic on the 483 residual rows.
Each exact quantity enters through an enclosure from the state,
variational, or boundary evaluation. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

def stateRoundoff : ℚ := 1/10^15
def secantRoundoff : ℚ := 1/10^15

def chartValueAllowance (side : Boundary) : ℚ :=
  if side.val=0 then 1002/10^12 else 751/10^12

def chartDerivativeAllowance (side : Boundary) : ℚ :=
  if side.val=0 then 1343/10^10 else 544/10^10

def guardInterval (I : QInterval) (ε : ℚ) : QInterval := ⟨I.lo-ε,I.hi+ε⟩

def digitScale : ℚ := 2^72

def rounded (I : QInterval) : QInterval :=
  ⟨(⌊I.lo*digitScale⌋:ℤ)/digitScale,(⌈I.hi*digitScale⌉:ℤ)/digitScale⟩

def stateEndpointBox (j : Fin 160) (wide : Bool) (i : Fin 3) : QInterval :=
  rounded (guardInterval (storedEndpoint j (stateSlot wide) i) stateRoundoff)

def variationalEndpointBox (j : Fin 160) (k i : Fin 3) : QInterval :=
  rounded (guardInterval (storedEndpoint j (columnSlot k) i) secantRoundoff)

def chartEndpointBox (side : Boundary) (i : Fin 3) : QInterval :=
  rounded (guardInterval (finiteTraceBox side false i) (chartValueAllowance side))

def chartColumnBox (side : Boundary) (i : Fin 3) : QInterval :=
  rounded (guardInterval (finiteTracePrimeBox side true i) (chartDerivativeAllowance side))

def integerRow (j : Fin 161) (i : Fin 3) : Index :=
  ⟨3*j.val+i.val,by omega⟩

private def toBlock (k : Index) : Fin 161 := ⟨k.val/3,by omega⟩
private def toComponent (k : Index) : Fin 3 := ⟨k.val%3,by omega⟩

def centerRowBox (p : Index) : QInterval :=
  let j := toBlock p
  let i := toComponent p
  if j.val=0 then
    QInterval.sub (QInterval.point (nodeQ 0 i)) (chartEndpointBox 0 i)
  else
    let k : Fin 160 := ⟨j.val-1,by omega⟩
    let U := stateEndpointBox k false i
    if hj : j.val<160 then QInterval.sub (QInterval.point (nodeQ ⟨j.val,hj⟩ i)) U
    else QInterval.sub U (chartEndpointBox 1 i)

private def signedStep (j : Fin 160) (I : QInterval) : QInterval :=
  if j.val=159 then I else QInterval.neg I

def durationColumn (p : Index) : QInterval :=
  let j := toBlock p
  if j.val=0 then QInterval.point 0
  else
    let k : Fin 160 := ⟨j.val-1,by omega⟩
    let I := lorenzInterval (stateEndpointBox k true) (toComponent p)
    signedStep k (QInterval.mul (QInterval.point (1/160)) I)

def coordColumn (j : Index) : List (Index × QInterval) :=
  if hj : j.val<480 then
    let n : Fin 160 := ⟨j.val/3,by omega⟩
    let c := toComponent j
    (j,QInterval.point 1) ::
      (List.ofFn (fun i : Fin 3 =>
        (integerRow ⟨n.val+1,by omega⟩ i,signedStep n (variationalEndpointBox n c i))))
  else if j=unstablePhase then
    List.ofFn (fun i : Fin 3 => (integerRow 0 i,QInterval.neg (chartColumnBox 0 i)))
  else if j=stablePhase then
    List.ofFn (fun i : Fin 3 => (integerRow 160 i,QInterval.neg (chartColumnBox 1 i)))
  else
    List.ofFn (fun i : Index => (i,durationColumn i))

def sumBoxes (terms : List QInterval) : QInterval :=
  terms.foldr QInterval.add (QInterval.point 0)

def matrixQ (i j : Index) : ℚ := (matrixInt i j:ℚ)/matrixDenom

private instance : Inhabited QInterval := ⟨QInterval.point 0⟩

def preconditionedRowMass (f : Array QInterval) (i : Index) : ℚ :=
  (intervalSum (fun k : Index =>
    QInterval.mul (QInterval.point (matrixQ i k)) f[k.val]!)).mag / rowWeight i

def signedRowDefect (J : Array (List (Index × QInterval))) (i : Index) : ℚ :=
  ∑ j : Index,
    let col := J[j.val]!
    let AJ := sumBoxes (col.map (fun (k,v) => QInterval.mul (QInterval.point (matrixQ i k)) v))
    let B := QInterval.mul (QInterval.point (rowWeight j/rowWeight i)) AJ
    (QInterval.sub (QInterval.point (if i=j then 1 else 0)) B).mag

def centerValues : Array QInterval := Array.ofFn centerRowBox
def enclosedColumns : Array (List (Index×QInterval)) := Array.ofFn coordColumn

theorem finite_weighted_Y : ∀ i : Index, preconditionedRowMass centerValues i ≤ 3/500000 := by
  native_decide

theorem finite_weighted_Q : ∀ i : Index, signedRowDefect enclosedColumns i ≤ 1/5 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
