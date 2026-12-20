import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ColumnAtoms

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnDetection

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.StencilFormula

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim
abbrev headSpace := Head seriesWeight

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

def weakJacColumn (o : Label) (p : Slot) : Rows := weakHeadColumn o p + weakDiag o p + weakOff o p

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
