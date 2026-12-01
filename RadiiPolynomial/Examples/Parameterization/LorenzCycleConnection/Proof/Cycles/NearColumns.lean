import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.FourierColumns

/-! For the finitely many input modes within twice the center cutoff, an
interaction landing in the inverse head uses that actual inverse column.
An interaction landing outside it uses the analytic diagonal return. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
noncomputable section

def nearCharge (w : Window) (k : Int) (e : Interaction) : Nat :=
  let p := k + e.shift
  if 100<p.natAbs then w.up p * e.mag * scale * inverseDen
  else if 100<k.natAbs then w.caps[sourceIndex e.n e.component p]! * e.mag * 101 * w.freq
  else 0

def nearDen (w : Window) : Nat := massGrid*jacDen*inverseDen*101*w.freq

def checkReturnedColumns (o : Label) : Bool :=
  let w := windowData o
  (List.range 2).all fun n => (List.range 3).all fun j =>
    let t := (stencil (center o) n j).toList
    (List.range 401).all fun i =>
      let k := (i:Int) - 200
      decide (1000 * (t.map (nearCharge w k)).sum ≤
        nearThousand o * w.dn k * jacDen * inverseDen * 101 * w.freq)

theorem near_columns_checked (o : Label) : checkReturnedColumns o = true := by
  cases o <;> native_decide

theorem near_checked (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (hk : k.natAbs≤200) :
    1000*((stencil (center o) n j).toList.map (nearCharge (windowData o) k)).sum ≤
      nearThousand o*(windowData o).dn k*jacDen*inverseDen*101*(windowData o).freq := by
  have h := near_columns_checked o
  unfold checkReturnedColumns at h
  have hn := List.all_eq_true.mp h n.val (List.mem_range.mpr n.isLt)
  have hj := List.all_eq_true.mp hn j.val (List.mem_range.mpr j.isLt)
  have hi : (k+200).toNat<401 := by omega
  have h' := of_decide_eq_true (List.all_eq_true.mp hj (k+200).toNat (List.mem_range.mpr hi))
  have he : (((k+200).toNat:Int)-200)=k := by omega
  simpa only [he] using h'

theorem head_stencil_return (o : Label) (e : Interaction) (k : Int) (hn : e.n<2)
    (hj : e.component<3) (hp : (k+e.shift).natAbs≤100) :
    ‖returnColumn o (outputSlot e k)‖ ≤
      ((windowData o).caps[sourceIndex e.n e.component (k+e.shift)]!:ℝ) /
      ((massGrid*inverseDen:Nat):ℝ) := by
  have hi : sourceIndex e.n e.component (k+e.shift)<dim := by
    unfold sourceIndex dim
    omega
  let i : Fin dim := ⟨_,hi⟩
  have hh : indexOf (outputSlot e k)=some i := by
    simp [outputSlot,indexOf,hp,i,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hj]
  rw [returnColumn,hh]
  change ‖embedded (atColumn (decoded o) i.val)‖ ≤ ((windowData o).caps[i.val]!:ℝ) / _
  rw [cap_at o i]
  exact embedded_le _

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
