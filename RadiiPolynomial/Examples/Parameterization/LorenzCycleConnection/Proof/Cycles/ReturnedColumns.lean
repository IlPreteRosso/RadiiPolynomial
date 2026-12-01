import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CenteredCertificate

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.StencilFormula

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim
abbrev headSpace := Head seriesWeight

theorem include_head_coeff (x : headSpace) (i : Fin dim) :
    lpOneAlg.toRealSeq (includeHead x) (slotOf i) = lpOneAlg.toRealSeq x i := by
  let left := (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ w) (slotOf i)).comp includeHead
  let right := lpOneAlg.coeffCLM (E:=WeightedScalar ℂ seriesWeight) i
  have eq : left=right := by
    apply lpOneAlg.continuousLinearMap_ext
    intro j
    simp [left,right,includeHead,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,slot_inj.eq_iff]
  exact DFunLike.congr_fun eq x

theorem include_tail_coeff (x : headSpace) (p : Slot) (hp : indexOf p=none) :
    lpOneAlg.toRealSeq (includeHead x) p = 0 := by
  let left := (lpOneAlg.coeffCLM (E:=WeightedScalar ℂ w) p).comp includeHead
  have eq : left=0 := by
    apply lpOneAlg.continuousLinearMap_ext
    intro j
    have hn : p≠slotOf j := by rintro rfl;rw [index_slot] at hp;contradiction
    simp [left,includeHead,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,hn]
  exact DFunLike.congr_fun eq x

def weakHeadSum (x : headSpace) : Rows :=
  ∑ i, lpOneAlg.single (slotOf i) (lpOneAlg.toRealSeq x i)

theorem weakHeadSum_head (x : headSpace) (i : Fin dim) :
    lpOneAlg.toRealSeq (weakHeadSum x) (slotOf i) = lpOneAlg.toRealSeq x i := by
  change lpOneAlg.coeffCLM (E:=WeightedScalar ℂ weak) (slotOf i) _ = _
  simp [weakHeadSum,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,slot_inj.eq_iff]

theorem weakHeadSum_tail (x : headSpace) (p : Slot) (hp : indexOf p=none) :
    lpOneAlg.toRealSeq (weakHeadSum x) p = 0 := by
  change lpOneAlg.coeffCLM (E:=WeightedScalar ℂ weak) p _ = _
  have hn (i : Fin dim) : p≠slotOf i := by rintro rfl;rw [index_slot] at hp;contradiction
  simp [weakHeadSum,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,hn]

theorem return_weak_head (o : Label) (x : headSpace) :
    fullReturn o (weakHeadSum x) =
    includeHead (matrixCLM seriesWeight seriesWeight (returnHead o) x) := by
  apply lpOneAlg.ext_toRealSeq;funext p
  cases h : indexOf p with
  | some i =>
    rw [←slot_index h,return_head_row,include_head_coeff,matrixCLM_coeff]
    simp only [weakHeadSum_head]
  | none => rw [return_tail_row _ _ h,include_tail_coeff _ _ h,weakHeadSum_tail _ _ h,mul_zero]

def weakHeadColumn (o : Label) (p : Slot) : Rows :=
  weakHeadSum (matrixCLM seriesWeight seriesWeight (derivativeHead o) (projectAtom p))

def weakDiag (o : Label) (p : Slot) : Rows := match p with
  | .mode n _j k => if k.natAbs>100 then lpOneAlg.single p (tailSymbol (center o) n.val k) else 0
  | _ => 0

def weakTerm (o : Label) (n : Fin 2) (j : Fin 3) (e : Interaction) (k : ℤ) : Rows :=
  if k.natAbs≤100 ∧ (k+e.shift).natAbs≤100 then 0
  else lpOneAlg.single (outputSlot e k) ((Joff (center o) n j e.n e.component e.shift:ℂ)/(jacDen:ℂ))

def weakOff (o : Label) : Slot → Rows
  | .mode n j k => ((stencil (center o) n j).toList.map fun e => weakTerm o n j e k).sum
  | _ => 0

theorem return_off (o : Label) (p : Slot) : fullReturn o (weakOff o p) = offAtom o p := by
  cases p with
  | frequency | rate => simp [weakOff,offAtom]
  | mode n j k =>
    simp only [weakOff,offAtom,offColumn,map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    change fullReturn o (weakTerm o n j e k) = signedTerm o n j e k
    by_cases h : k.natAbs≤100 ∧ (k+e.shift).natAbs≤100
    · simp [weakTerm,signedTerm,h]
    · rw [weakTerm,signedTerm,ite_eq_right h,ite_eq_right h,lpOneAlg.single_smul,map_smul,fullReturn_single]

theorem returned_diagonal (o : Label) (p : Slot) :
    fullReturn o (weakDiag o p) = lpOneAlg.single p 1 - includeHead (projectAtom p) := by
  cases hp : indexOf p with
  | some i =>
    rw [←slot_index hp,projectAtom,index_slot]
    simp only [includeHead,lpOneAlg.liftCLM_single,one_smul,sub_self]
    have h : weakDiag o (slotOf i)=0 := by
      rw [slot_index hp]
      cases p with
      | frequency | rate => rfl
      | mode n j k =>
        have hl : ¬ 100<k.natAbs := by intro hh;rw [index_none_mode.mpr hh] at hp;contradiction
        simp [weakDiag,hl]
    rw [h,map_zero]
  | none =>
    rw [projectAtom,hp,map_zero,sub_zero]
    cases p with
    | frequency | rate => simp [indexOf] at hp
    | mode n j k =>
      have hk := index_none_mode.mp hp
      have ht := tailCoefficient_ne o _ hp
      change (tailSymbol (center o) n.val k)⁻¹≠0 at ht
      rw [weakDiag,ite_eq_left hk,lpOneAlg.single_smul,map_smul,fullReturn_single,returnColumn,hp]
      change tailSymbol (center o) n.val k • (lpOneAlg.single (.mode n j k) (tailCoefficient o (.mode n j k)) : State) = _
      rw [lpOneAlg.single_smul (E:=WeightedScalar ℂ w) (Slot.mode n j k) (tailCoefficient o (.mode n j k)),smul_smul]
      have hn : tailSymbol (center o) n.val k ≠ 0 := by
        intro hz;rw [hz,inv_zero] at ht;exact ht rfl
      simp only [tailCoefficient,mul_inv_cancel₀ hn,one_smul]

def weakJacColumn (o : Label) (p : Slot) : Rows := weakHeadColumn o p + weakDiag o p + weakOff o p

set_option maxRecDepth 8192 in
theorem assembled_derivative_on_atom (o : Label) (p : Slot) :
    fullReturn o (weakJacColumn o p) = correctionLinear o (lpOneAlg.single p 1) := by
  simp only [weakJacColumn,map_add,weakHeadColumn,return_weak_head,returned_diagonal,return_off,
    correctionLinear,defect,finitePart,sub_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    projectHead,lpOneAlg.liftCLM_single,one_smul,offOperator,map_sub]
  abel

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
