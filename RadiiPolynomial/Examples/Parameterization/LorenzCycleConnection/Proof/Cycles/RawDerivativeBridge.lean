import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.StencilRows

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.HeadEntries

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleBridge

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
noncomputable section
attribute [local irreducible] dim
attribute [local simp] lpOneAlg.toRealSeq_zero

private theorem weakHead_read (o : Label) (i j : Fin dim) :
    rowCoeff (slotOf i) (weakHeadColumn o (slotOf j)) = derivativeHead o i j := by
  change lpOneAlg.toRealSeq (weakHeadSum _) (slotOf i) = _
  rw [weakHeadSum_head,projectAtom,index_slot,matrixCLM_single,column_coeff]

private theorem head_column_outside (o : Label) (p q : Slot)
    (h : indexOf p=none ∨ indexOf q=none) :
    rowCoeff q (weakHeadColumn o p)=0 := by
  rcases h with hp|hq
  · simp [weakHeadColumn,projectAtom,hp,weakHeadSum,lpOneAlg.toRealSeq_single]
  · exact weakHeadSum_tail _ _ hq

private theorem heads_have_no_extra (o : Label) (p q : Slot)
    (h : indexOf p≠none) (g : indexOf q≠none) :
    rowCoeff q (weakOff o p)=0 := by
  cases p with
  | frequency | rate => simp [weakOff]
  | mode n j k =>
    cases q with
    | frequency | rate => exact off_gauge_zero _ _ _ _ _ (by simp)
    | mode b c l =>
      have hk : k.natAbs≤100 := by by_contra! z; exact h (index_none_mode.mpr z)
      have hl : l.natAbs≤100 := by by_contra! z; exact g (index_none_mode.mpr z)
      rw [off_mode_entry,ite_eq_left ⟨hk,hl⟩]

private theorem diag_zero_on_head (o : Label) (p : Slot) (h : indexOf p≠none) :
    weakDiag o p=0 := by
  cases p with
  | frequency | rate => rfl
  | mode n j k =>
    have hh : ¬100<k.natAbs := fun z => h (index_none_mode.mpr z)
    simp [weakDiag,hh]

private theorem mode_outside (o : Label) (n b : Fin 2) (j c : Fin 3) (k l : ℤ)
    (h : 100<k.natAbs ∨ 100<l.natAbs) :
    rowCoeff (.mode b c l) (rawJac o (stateAtom (.mode n j k))) =
      rowCoeff (.mode b c l) (weakDiag o (.mode n j k)) + rowCoeff (.mode b c l) (weakOff o (.mode n j k)) := by
  rw [raw_mode_entry,off_mode_entry,ite_eq_right (by omega : ¬(k.natAbs≤100 ∧ l.natAbs≤100))]
  congr 1
  by_cases he : n=b ∧ j=c ∧ k=l
  · obtain ⟨rfl,rfl,rfl⟩:=he
    have hh : 100<k.natAbs := by omega
    simp [weakDiag,hh,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single]
  · have hne : Slot.mode b c l ≠ Slot.mode n j k := by
      intro eq; simp only [Slot.mode.injEq] at eq
      exact he ⟨eq.1.symm,eq.2.1.symm,eq.2.2.symm⟩
    rw [ite_eq_right he,weakDiag]
    split <;> simp [rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,hne]

private theorem outside_equal (o : Label) (p q : Slot) (h : indexOf p=none ∨ indexOf q=none) :
    rowCoeff q (rawJac o (stateAtom p)) = rowCoeff q (weakJacColumn o p) := by
  simp only [weakJacColumn,map_add,head_column_outside o p q h,zero_add]
  cases p with
  | frequency | rate =>
    rcases h with hp|hq
    · simp [indexOf] at hp
    · cases q with
      | frequency | rate => simp [indexOf] at hq
      | mode b c l =>
        have hh : ¬ l.natAbs≤100 := by have := index_none_mode.mp hq; omega
        rw [scalar_input_entry _ _ (by simp)]
        simp [weakOff,weakDiag,fieldAt,hh]
  | mode n j k =>
    cases q with
    | frequency | rate =>
      have hp : indexOf (.mode n j k)=none := h.resolve_right (by simp [indexOf])
      rw [scalar_output_entry _ _ _ (by simp),off_gauge_zero _ _ _ _ _ (by simp)]
      simp [gaugeNum,hp,weakDiag,index_none_mode.mp hp,rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single]
    | mode b c l => exact mode_outside o n b j c k l (h.imp index_none_mode.mp index_none_mode.mp)

theorem rawJac_column (o : Label) (p : Slot) :
    rawJac o (stateAtom p) = weakJacColumn o p := by
  apply lpOneAlg.ext_toRealSeq;funext q
  rw [←lpOneAlg.coeffCLM_apply (E:=WeightedScalar ℂ weak),←lpOneAlg.coeffCLM_apply (E:=WeightedScalar ℂ weak)]
  change rowCoeff q (rawJac o (stateAtom p))=rowCoeff q (weakJacColumn o p)
  cases hp : indexOf p with
  | none => exact outside_equal o p q (.inl hp)
  | some j =>
    cases hq : indexOf q with
    | none => exact outside_equal o p q (.inr hq)
    | some i =>
      have hm := heads_have_no_extra o p q (by simp [hp]) (by simp [hq])
      have hd := diag_zero_on_head o p (by simp [hp])
      simp only [weakJacColumn,map_add,hd,hm,add_zero]
      rw [←slot_index hp,←slot_index hq,weakHead_read]
      simpa only [rowCoeff,lpOneAlg.coeffCLM_apply] using actual_head_derivative o i j

set_option maxRecDepth 8192 in
theorem actual_returned_derivative (o : Label) : (fullReturn o).comp (rawJac o) = correctionLinear o := by
  apply lpOneAlg.continuousLinearMap_ext
  intro p
  rw [ContinuousLinearMap.comp_apply]
  exact (congrArg (fullReturn o) (rawJac_column o p)).trans (assembled_derivative_on_atom o p)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
