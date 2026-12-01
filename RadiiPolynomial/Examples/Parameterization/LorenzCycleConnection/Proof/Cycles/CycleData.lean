import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.SparseApply

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.PacketCheck

/-! Data for the two regenerated Lorenz periodic orbits and their first normal
modes. Each 1,208 dimensional head has two levels, three coordinates per
Fourier mode and 201 modes, followed by frequency and exponent. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
def inverseDen : Nat := 2^32
def massGrid : Nat := 2^35

structure Gauge where
  left : Nat
  right : Nat
  twice : GI
  target : Int
  deriving Inhabited

def parseGauges (s : String) : Option (Array Gauge) := do
  let mut xs := #[]
  for line in s.lines do
    let [i,j,a,b,t] := line.toString.splitOn " " | return ← none
    xs := xs.push ⟨←i.toNat?,←j.toNat?,⟨←a.toInt?,←b.toInt?⟩,←t.toInt?⟩
  return xs

def gaugeResult : Label → Option (Array Gauge)
  | .ab => parseGauges (include_str "ab.gauges")
  | .aab => parseGauges (include_str "aab.gauges")
def chunks : Label → Array String
  | .ab => #[(include_str "ab.b64")]
  | .aab => #[(include_str "aab.b64")]
def gauges (o : Label) := (gaugeResult o).getD #[]

def sourceIndex (n j : Nat) (k : Int) : Nat := n*603 + 3*(k+100).toNat + j
def fieldAt (v : Array GI) (n j : Nat) (k : Int) : GI :=
  if n<2 && j<3 && k.natAbs≤100 then v[sourceIndex n j k]?.getD 0 else 0
def frequency (v : Array GI) := (v[1206]?.getD 0).re
def exponent (v : Array GI) := (v[1207]?.getD 0).re

def weightUp (k : Int) : Nat := ⌈(massGrid:ℚ)*(103/100:ℚ)^k.natAbs⌉₊
def ceilMod (a : GI) : Nat := Nat.sqrt (a.re.natAbs^2+a.im.natAbs^2)+1

def TableCheck (o : Label) : Prop :=
  (centerResult o).map Array.size = some dim ∧ (gaugeResult o).map Array.size = some 2 ∧
  2*(scale:Int)<frequency (center o) ∧ (center o)[1206]!.im=0 ∧ (center o)[1207]!.im=0 ∧
  (readChunks dim (chunks o)).map Array.size = some dim
instance (o : Label) : Decidable (TableCheck o) := by unfold TableCheck;infer_instance
theorem tables_checked (o : Label) : TableCheck o := by cases o <;> native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
