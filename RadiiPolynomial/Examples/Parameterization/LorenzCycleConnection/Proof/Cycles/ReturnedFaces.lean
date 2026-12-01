import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnedResidual

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.GaugeCheck

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim scale residualDen center gauges centerState

theorem coeff_sum {m : Nat} (f : Fin m → State) (p : Slot) :
    lpOneAlg.toRealSeq (∑ i, f i) p = ∑ i, lpOneAlg.toRealSeq (f i) p :=
  map_sum (lpOneAlg.coeffCLM p) f Finset.univ

def wideIndex (n : Fin 2) (j : Fin 3) (k : Int) (hk : k.natAbs≤200) : Fin 2406 :=
  ⟨tableSlot n.val j.val k, by unfold tableSlot; have hn:=n.isLt;have hj:=j.isLt;omega⟩

theorem wideIndex_parts (n : Fin 2) (j : Fin 3) (k : Int) (hk : k.natAbs≤200) :
    (wideIndex n j k hk).val/1203=n.val ∧ (wideIndex n j k hk).val%3=j.val ∧
    (((wideIndex n j k hk).val/3%401:Nat):Int)-200=k := by
  dsimp [wideIndex,tableSlot]
  have hn:=n.isLt;have hj:=j.isLt
  omega

theorem tailSlot_wide (n : Fin 2) (j : Fin 3) (k : Int) (hk : k.natAbs≤200) :
    tailSlot (wideIndex n j k hk) = .mode n j k := by
  have h:=wideIndex_parts n j k hk
  simp only [tailSlot,Slot.mode.injEq]
  exact ⟨Fin.ext h.1,Fin.ext h.2.1,h.2.2⟩

theorem tailSlot_inj : Function.Injective tailSlot := by
  intro i j h
  have hi:=i.isLt;have hj:=j.isLt
  simp only [tailSlot,Slot.mode.injEq,Fin.mk.injEq] at h
  apply Fin.ext
  omega

theorem wide_mode_range (i : Fin 2406) :
    ((((i.val/3%401:Nat):Int)-200)).natAbs ≤ 200 := by omega

theorem tailSlot_not_head (i : Fin 2406)
    (hi : 100<((((i.val/3%401:Nat):Int)-200)).natAbs) (j : Fin dim) :
    tailSlot i ≠ slotOf j := by
  have hn : indexOf (tailSlot i)=none := index_none_mode.mpr hi
  intro he
  have hh:=congrArg indexOf he
  rw [hn,index_slot] at hh
  contradiction

theorem returned_head_coeff (d : ResidualData) (j : Fin dim) :
    lpOneAlg.toRealSeq d.returned (slotOf j) = matrixRow d.cols d.rhs j.val := by
  rw [ResidualData.returned,lpOneAlg.toRealSeq_add,Pi.add_apply,coeff_sum,coeff_sum]
  have hh : (∑ i : Fin dim, lpOneAlg.toRealSeq (returnedHeadTerm d i) (slotOf j)) =
      matrixRow d.cols d.rhs j.val := by
    simp [returnedHeadTerm,lpOneAlg.toRealSeq_single,slot_inj.eq_iff]
  have ht : (∑ i : Fin 2406, lpOneAlg.toRealSeq (returnedTailTerm d i) (slotOf j))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    unfold returnedTailTerm
    dsimp only
    split_ifs with hi
    · simp [lpOneAlg.toRealSeq_single, Ne.symm (tailSlot_not_head i hi j)]
    · simp [lpOneAlg.toRealSeq_zero]
  rw [hh,ht,add_zero]

theorem returned_headPart_tail (d : ResidualData) (p : Slot) (hp : indexOf p=none) :
    (∑ i : Fin dim, lpOneAlg.toRealSeq (returnedHeadTerm d i) p)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hn : p ≠ slotOf i := by intro he; rw [he,index_slot] at hp; contradiction
  simp [returnedHeadTerm,lpOneAlg.toRealSeq_single,hn]

theorem tailTerm_wide (d : ResidualData) (n : Fin 2) (j : Fin 3) (k : Int)
    (hk : k.natAbs≤200) (ho : 100<k.natAbs) :
    returnedTailTerm d (wideIndex n j k hk) =
      lpOneAlg.single (.mode n j k)
        ((coord d.rows (tableSlot n.val j.val k):ℂ)/(residualDen:ℂ)/tailSymbol d.center n.val k) := by
  have h:=wideIndex_parts n j k hk
  simp only [returnedTailTerm,h.1,h.2.2,ite_eq_left ho,tailSlot_wide]
  rfl

theorem returned_tail_coeff (d : ResidualData) (n : Fin 2) (j : Fin 3) (k : Int)
    (ho : 100<k.natAbs) (hk : k.natAbs≤200) :
    lpOneAlg.toRealSeq d.returned (.mode n j k) =
      ((coord d.rows (tableSlot n.val j.val k):ℂ)/(residualDen:ℂ))/tailSymbol d.center n.val k := by
  rw [ResidualData.returned,lpOneAlg.toRealSeq_add,Pi.add_apply,coeff_sum,coeff_sum,
    returned_headPart_tail d _ (index_none_mode.mpr ho),zero_add]
  rw [Finset.sum_eq_single (wideIndex n j k hk)]
  · rw [tailTerm_wide d n j k hk ho,lpOneAlg.toRealSeq_single,ite_eq_left rfl]
  · intro i _ hne
    have hn : (.mode n j k) ≠ tailSlot i := by
      intro he
      have h' : tailSlot (wideIndex n j k hk)=tailSlot i := (tailSlot_wide n j k hk).trans he
      exact hne (tailSlot_inj h').symm
    unfold returnedTailTerm
    dsimp only
    split_ifs <;> simp [lpOneAlg.toRealSeq_single,lpOneAlg.toRealSeq_zero,hn]
  · simp

theorem returned_outside_coeff (d : ResidualData) (n : Fin 2) (j : Fin 3) (k : Int)
    (hk : 200<k.natAbs) : lpOneAlg.toRealSeq d.returned (.mode n j k)=0 := by
  rw [ResidualData.returned,lpOneAlg.toRealSeq_add,Pi.add_apply,coeff_sum,coeff_sum,
    returned_headPart_tail d _ (index_none_mode.mpr (by omega)),zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hn : (.mode n j k) ≠ tailSlot i := by
    intro he
    have he' := (Slot.mode.inj he).2.2
    have hi := wide_mode_range i
    rw [←he'] at hi
    omega
  unfold returnedTailTerm
  dsimp only
  split_ifs <;> simp [lpOneAlg.toRealSeq_single,lpOneAlg.toRealSeq_zero,hn]

theorem allRows_read (v : Array GI) (i : Fin 2406) :
    coord (allRows v) i.val = residualAt v (i.val/1203) (i.val%3) (((i.val/3%401:Nat):Int)-200) := by
  simp [coord,allRows,i.isLt]

theorem allRows_wide_read (v : Array GI) (n : Fin 2) (j : Fin 3) (k : Int) (hk : k.natAbs≤200) :
    coord (allRows v) (tableSlot n.val j.val k) = residualAt v n.val j.val k := by
  have h:=allRows_read v (wideIndex n j k hk)
  rw [(wideIndex_parts n j k hk).1,(wideIndex_parts n j k hk).2.1,
    (wideIndex_parts n j k hk).2.2] at h
  exact h

attribute [local irreducible] allRows headRows

theorem data_center (o : Label) : (dataFor o).center=center o := by unfold dataFor;rfl
theorem data_rows (o : Label) : (dataFor o).rows=allRows (center o) := by unfold dataFor;rfl
theorem data_rhs (o : Label) : (dataFor o).rhs=headRows (center o) (gauges o) (allRows (center o)) := by unfold dataFor;rfl
theorem data_cols (o : Label) : (dataFor o).cols=decoded o := by unfold dataFor;rfl

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
