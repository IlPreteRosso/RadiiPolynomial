import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleData

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

/-- The signed Fourier coefficient of x times coordinate j, at Taylor degree n.
Index l enumerates the complete support of the first factor. -/
def xyCoefficient (v : Array GI) (j n : Nat) (k : Int) : GI :=
  ((List.range (n+1)).map fun m =>
    ((List.range 201).map fun (i : Nat) =>
      let l : Int := (i:Int)-100
      fieldAt v m 0 l * fieldAt v (n-m) j (k-l)).sum).sum

/-- Integer numerator for the cycle and Floquet residual at denominator 6·2^160.
The Floquet equation at degree one is the linearization along the cycle. -/
def residualAt (v : Array GI) (n j : Nat) (k : Int) : GI :=
  let x := fieldAt v n 0 k
  let y := fieldAt v n 1 k
  let z := fieldAt v n 2 k
  let t : GI := ⟨(n:Int)*exponent v,k*frequency v⟩
  let s : GI := (scale : GI)
  match j with
  | 0 => 6*((t+10*s)*x-10*s*y)
  | 1 => 6*((t+s)*y-28*s*x + xyCoefficient v 2 n k)
  | _ => (6*t+16*s)*z-6*xyCoefficient v 1 n k

def residualDen : Nat := 6*scale^2

/-- Both gauges are complex-linear extensions of real Fourier observations. -/
def gaugeResidual (v : Array GI) (g : Gauge) : GI :=
  let conjugate : GI := ⟨g.twice.re,-g.twice.im⟩
  3*(scale : GI)*(g.twice*v[g.left]! + conjugate*v[g.right]! - 2*(g.target:GI))

def tableSlot (n j : Nat) (k : Int) : Nat := (n*401 + (k+200).toNat)*3 + j

def allRows (v : Array GI) : Array GI :=
  Array.ofFn fun (i : Fin 2406) =>
    residualAt v (i.val/1203) (i.val%3) (((i.val/3%401 : Nat):Int)-200)

def headRows (v : Array GI) (gs : Array Gauge) (rows : Array GI) : Array GI :=
  (Array.ofFn fun (i : Fin 1206) => rows[tableSlot (i.val/603) (i.val%3) (((i.val/3%201 : Nat):Int)-100)]!)
    ++ gs.map (gaugeResidual v)

def headK (i : Nat) : Int := if i<1206 then ((i/3%201:Nat):Int)-100 else 0

def returnedSum (back : Array GI) : Nat :=
  ∑ i : Fin dim, weightUp (headK i.val) * ceilMod (coord back i.val)

def tailSum (v rows : Array GI) : ℚ :=
  let w := frequency v
  ∑ i : Fin 2406,
    let k := ((i.val/3%401:Nat):Int)-200
    if k.natAbs>100 then
      ((weightUp k * ceilMod (coord rows i.val) * scale : Nat):ℚ) /
        ((massGrid * residualDen * k.natAbs : Nat) * (w:ℚ))
    else 0

/-- Displacement inputs share one reconstruction of the finite raw equation. -/
structure ResidualData where
  cols : Array (List Entry)
  center : Array GI
  rows : Array GI
  rhs : Array GI
  frequency_pos : 0 < frequency center

@[irreducible] def dataFor (o : Label) : ResidualData :=
  let v:=center o
  let rows:=allRows v
  ⟨packetColumns dim (chunks o), v, rows, headRows v (gauges o) rows,
    lt_trans (show (0:ℤ)<2*(scale:ℤ) by decide +kernel) (tables_checked o).2.2.1⟩

def ResidualData.bound (d : ResidualData) : ℚ :=
  (returnedSum (applyNumerator d.cols d.rhs dim):ℚ)/(massGrid*inverseDen*residualDen:Nat)+tailSum d.center d.rows

def computedY (o : Label) : ℚ := (dataFor o).bound

def yCap : Label → ℚ | .ab => 18/10^15 | .aab => 36/10^14

theorem ab_residual_check : computedY .ab ≤ yCap .ab := by native_decide
theorem aab_residual_check : computedY .aab ≤ yCap .aab := by native_decide
theorem both_residual_checks (o : Label) : computedY o ≤ yCap o := by
  cases o with | ab => exact ab_residual_check | aab => exact aab_residual_check

theorem xyCoefficient_outside (v : Array GI) (j n : Nat) (k : Int) (hk : 200 < k.natAbs) :
    xyCoefficient v j n k = 0 := by
  unfold xyCoefficient
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have hin := List.mem_range.mp hi
  have ho : ¬(k-((i:Int)-100)).natAbs ≤ 100 := by omega
  simp [fieldAt,ho]

theorem residual_outside (v : Array GI) (n j : Nat) (k : Int) (hk : 200 < k.natAbs) :
    residualAt v n j k = 0 := by
  have h : ¬k.natAbs ≤ 100 := by omega
  cases j with
  | zero => simp [residualAt, fieldAt, h]
  | succ j => cases j <;> simp [residualAt,fieldAt,h,xyCoefficient_outside v _ n k hk]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
