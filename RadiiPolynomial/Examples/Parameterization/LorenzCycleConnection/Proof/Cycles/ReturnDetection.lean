import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleReturn

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleDetection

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

theorem return_head_row (o : Label) (x : Rows) (i : Fin dim) :
    lpOneAlg.toRealSeq (fullReturn o x) (slotOf i) =
      ∑ j : Fin dim, returnHead o i j * lpOneAlg.toRealSeq x (slotOf j) := by
  let lhs : Rows →L[ℂ] ℂ := (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ w) (slotOf i)).comp (fullReturn o)
  let rhs : Rows →L[ℂ] ℂ := ∑ j : Fin dim, returnHead o i j • lpOneAlg.coeffCLM (E:=WeightedScalar ℂ weak) (slotOf j)
  have h : lhs=rhs := by
    apply lpOneAlg.continuousLinearMap_ext
    intro p
    simp only [lhs,rhs,ContinuousLinearMap.comp_apply,fullReturn_single,sum_apply,
      _root_.smul_apply,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,smul_eq_mul]
    cases hp : indexOf p with
    | none =>
      have hn (j : Fin dim) : slotOf j ≠ p := by rintro rfl;rw [index_slot] at hp;contradiction
      simp [returnColumn,hp,lpOneAlg.toRealSeq_single,hn]
    | some j =>
      have he := slot_index hp
      subst p
      simp only [returnColumn,index_slot,embedded_head]
      simp [slot_inj.eq_iff,returnHead,Afinite,decoded]
  simpa [lhs,rhs,smul_eq_mul] using DFunLike.congr_fun h x

theorem return_tail_row (o : Label) (x : Rows) {p : Slot} (hp : indexOf p=none) :
    lpOneAlg.toRealSeq (fullReturn o x) p = tailCoefficient o p * lpOneAlg.toRealSeq x p := by
  let lhs : Rows →L[ℂ] ℂ := (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ w) p).comp (fullReturn o)
  let rhs : Rows →L[ℂ] ℂ := tailCoefficient o p • lpOneAlg.coeffCLM (E:=WeightedScalar ℂ weak) p
  have h : lhs=rhs := by
    apply lpOneAlg.continuousLinearMap_ext
    intro q
    simp only [lhs,rhs,ContinuousLinearMap.comp_apply,fullReturn_single,
      _root_.smul_apply,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,smul_eq_mul]
    cases hq : indexOf q with
    | none => by_cases hh : p=q <;> simp [returnColumn,hq,lpOneAlg.toRealSeq_single,hh]
    | some j =>
      have hne : p ≠ q := by rintro rfl;rw [hp] at hq;contradiction
      simp [returnColumn,hq,embedded_tail _ hp,hne]
  simpa [lhs,rhs,smul_eq_mul] using DFunLike.congr_fun h x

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

theorem fullReturn_injective (o : Label) : Function.Injective (fullReturn o) := by
  suffices h : ∀ x, fullReturn o x = 0 → x=0 by
    intro x y hxy
    exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,hxy,sub_self]))
  intro x hx
  have head := finite_zero_detector o (fun j => lpOneAlg.toRealSeq x (slotOf j)) (by
    intro i
    rw [←return_head_row o x i,hx]
    simp [lpOneAlg.toRealSeq_zero])
  apply lpOneAlg.ext_toRealSeq; funext p
  rw [lpOneAlg.toRealSeq_zero,Pi.zero_apply]
  cases hp : indexOf p with
  | some j => simpa [slot_index hp] using congrFun head j
  | none =>
    have hu := return_tail_row o x hp
    rw [hx,lpOneAlg.toRealSeq_zero,Pi.zero_apply] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (tailCoefficient_ne o p hp)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
