import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleReturn

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleDefectNorm

import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.BlockReturn

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim

theorem slot_inj : Function.Injective slotOf := by
  intro i j hij
  have h := congrArg indexOf hij
  simpa only [index_slot,Option.some.injEq] using h

private theorem entry_head (e : Entry) (i : Fin dim) :
    lpOneAlg.toRealSeq (entryVector e) (slotOf i) =
      (if e.row=i.val then (gaussian e:ℂ)/(inverseDen:ℂ) else 0) := by
  unfold entryVector
  split
  next h =>
    rw [lpOneAlg.toRealSeq_single]
    by_cases hi : e.row=i.val
    · have hj : (⟨e.row,h⟩:Fin dim)=i := Fin.ext hi
      simp [hi]
    · have hn : slotOf i ≠ slotOf ⟨e.row,h⟩ := fun h' => hi (congrArg Fin.val (slot_inj h')).symm
      simp [hn,hi]
  next h =>
    have hn : e.row ≠ i.val := fun eq => h (eq ▸ i.isLt)
    simp [lpOneAlg.toRealSeq_zero,hn]

theorem embedded_head (xs : List Entry) (i : Fin dim) :
    lpOneAlg.toRealSeq (embedded xs) (slotOf i) = (numeratorAt xs i.val:ℂ)/(inverseDen:ℂ) := by
  induction xs with
  | nil => simp [embedded,numeratorAt,lpOneAlg.toRealSeq_zero]
  | cons e xs h =>
    change lpOneAlg.toRealSeq (entryVector e + embedded xs) (slotOf i) = _
    rw [lpOneAlg.toRealSeq_add,Pi.add_apply,entry_head,h]
    by_cases eq : e.row=i.val <;> simp [numeratorAt,eq,add_div]

theorem embedded_tail (xs : List Entry) {p : Slot} (hp : indexOf p=none) :
    lpOneAlg.toRealSeq (embedded xs) p = 0 := by
  induction xs with
  | nil => simp [embedded,lpOneAlg.toRealSeq_zero]
  | cons e xs h =>
    change lpOneAlg.toRealSeq (entryVector e + embedded xs) p = _
    rw [lpOneAlg.toRealSeq_add,Pi.add_apply,h,add_zero]
    unfold entryVector
    split
    next hi =>
      have hn : p ≠ slotOf ⟨e.row,hi⟩ := by
        rintro rfl
        rw [index_slot] at hp
        contradiction
      simp [lpOneAlg.toRealSeq_single,hn]
    next => simp [lpOneAlg.toRealSeq_zero]

/-- The cycle layout: the head slots `slotOf` with their partial inverse `indexOf`. -/
def cycleLayout : lpOneAlg.BlockReturn.Layout Slot dim :=
  ⟨⟨slotOf, slot_inj⟩, indexOf, index_slot, slot_index⟩

/-- The decoded sparse column is the head vector of the matrix column. -/
private theorem embedded_eq_embed (o : Label) (j : Fin dim) :
    embedded (atColumn (decoded o) j.val) =
      lpOneAlg.BlockReturn.embed w cycleLayout (fun i => returnHead o i j) := by
  apply lpOneAlg.ext_toRealSeq; funext p
  cases hp : indexOf p with
  | none => rw [embedded_tail _ hp, lpOneAlg.BlockReturn.toRealSeq_embed_tail w cycleLayout _ hp]
  | some i =>
    rw [← slot_index hp, embedded_head]
    exact (lpOneAlg.BlockReturn.toRealSeq_embed_head w cycleLayout
      (fun i => returnHead o i j) i).symm

private theorem cycle_hhead (o : Label) (j : Fin dim) :
    ∑ i, ‖returnHead o i j‖ * w (cycleLayout.head i) ≤
      (weakC o:ℝ) * weak (cycleLayout.head j) :=
  ((lpOneAlg.BlockReturn.norm_embed w cycleLayout (fun i => returnHead o i j)).symm.trans
    (congrArg norm (embedded_eq_embed o j)).symm).trans_le (embedded_cap o j)

/-- The tail budget of the return: off the head,
`‖tailCoefficient o p‖ w p ≤ weakC o · weak p`. -/
theorem cycle_htail (o : Label) (p : Slot) (he : cycleLayout.index p = none) :
    ‖tailCoefficient o p‖ * w p ≤ (weakC o:ℝ) * weak p := by
  cases p with
  | frequency | rate => simp [cycleLayout, indexOf] at he
  | mode n j k =>
    have hk := index_none_mode.mp he
    have hf := (tables_checked o).2.2.1
    have hf' : (2:ℝ)*(scale:ℝ) < (frequency (center o):ℝ) := by exact_mod_cast hf
    have hs : (0:ℝ)<scale := by norm_num [scale]
    have hki : (1:ℝ) ≤ (k.natAbs:ℝ) := by exact_mod_cast (show 1 ≤ k.natAbs by omega)
    have hfreq : 0 < frequency (center o) := lt_trans (by norm_num [scale]) hf
    have hm := imag_lower (center o) n.val k hfreq
    have hden : (k.natAbs:ℝ) ≤ ‖tailSymbol (center o) n.val k‖ := by
      apply le_trans _ hm
      rw [le_div_iff₀ hs]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hc : (1:ℝ) ≤ weakC o := by cases o <;> norm_num [weakC]
    rw [tailCoefficient,norm_inv]
    change _ ≤ (weakC o:ℝ)*(geom k / max 1 |(k:ℝ)|)
    have heq : (k.natAbs:ℝ) = |(k:ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs k)
    rw [←heq,max_eq_right hki]
    apply le_trans _ (le_mul_of_one_le_left (by unfold geom;positivity) hc)
    change (‖tailSymbol (center o) n.val k‖)⁻¹ * geom k ≤ _
    rw [mul_comm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (w_pos (.mode n j k)).le (by linarith) hden

/-- The return: the block return of the decoded head matrix `returnHead o` on the cycle layout,
with the tail coefficients off the head. -/
def fullReturn (o : Label) : Rows →L[ℂ] State :=
  lpOneAlg.BlockReturn.blockCLM w weak cycleLayout (returnHead o) (tailCoefficient o)
    ⟨weakC o, cycle_htail o⟩

/-- The sharp bound of the return, from the decoded column caps and the tail budget. -/
theorem fullReturn_norm (o : Label) : ‖fullReturn o‖ ≤ weakC o :=
  lpOneAlg.BlockReturn.norm_blockCLM_le w weak cycleLayout (returnHead o) (tailCoefficient o) _
    (weakC o) (Nat.cast_nonneg _) (cycle_hhead o) (cycle_htail o)

/-- The return of an atom is its column: the decoded sparse column on the head, the tail
coefficient off the head. -/
theorem fullReturn_single (o : Label) (p : Slot) :
    fullReturn o (lpOneAlg.single p 1) = returnColumn o p := by
  cases hp : indexOf p with
  | none =>
    rw [fullReturn, lpOneAlg.BlockReturn.blockCLM_single_tail _ _ _ _ _ _ hp, one_mul,
      returnColumn, hp]
  | some j =>
    rw [← slot_index hp]
    simp only [returnColumn, index_slot]
    rw [embedded_eq_embed]
    exact (lpOneAlg.BlockReturn.blockCLM_single_head w weak cycleLayout (returnHead o)
      (tailCoefficient o) _ j 1).trans (one_smul _ _)

theorem return_head_row (o : Label) (x : Rows) (i : Fin dim) :
    lpOneAlg.toRealSeq (fullReturn o x) (slotOf i) =
      ∑ j : Fin dim, returnHead o i j * lpOneAlg.toRealSeq x (slotOf j) :=
  lpOneAlg.BlockReturn.toRealSeq_blockCLM_head w weak cycleLayout (returnHead o) (tailCoefficient o)
    ⟨weakC o, cycle_htail o⟩ x i

theorem return_tail_row (o : Label) (x : Rows) {p : Slot} (hp : indexOf p=none) :
    lpOneAlg.toRealSeq (fullReturn o x) p = tailCoefficient o p * lpOneAlg.toRealSeq x p :=
  lpOneAlg.BlockReturn.toRealSeq_blockCLM_tail w weak cycleLayout (returnHead o) (tailCoefficient o)
    ⟨weakC o, cycle_htail o⟩ x hp

theorem tailCoefficient_ne (o : Label) (p : Slot) (hp:indexOf p=none) : tailCoefficient o p ≠ 0 := by
  cases p with
  | frequency | rate => simp [indexOf] at hp
  | mode n j k =>
    have hki := index_none_mode.mp hp
    have hk : k ≠ 0 := by rintro rfl;norm_num at hki
    have hf : 0 < frequency (center o) := lt_trans (show (0:ℤ)<2*(scale:ℤ) by decide +kernel) (tables_checked o).2.2.1
    have hi : ((k:ℝ)*(frequency (center o):ℝ)/(scale:ℝ)) ≠ 0 := by
      apply div_ne_zero (mul_ne_zero (by exact_mod_cast hk) (by exact_mod_cast hf.ne')) (by norm_num [scale])
    apply inv_ne_zero
    intro he
    apply hi
    exact congrArg Complex.im he

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
