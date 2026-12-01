import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.LorenzEquation

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial
open scoped BigOperators
noncomputable section
attribute [local simp] lpOneAlg.toRealSeq_zero

abbrev stateAtom (p : Slot) : State := lpOneAlg.single p (1 : ℂ)
abbrev rowCoeff (p : Slot) : Rows →L[ℂ] ℂ := lpOneAlg.coeffCLM p

/-- Coefficient of the unordered pair of state and input components in
the derivative of the two nonlinear Lorenz terms. -/
def pairFactor (c j i : Fin 3) : ℂ :=
  (if i=0 ∧ j=2 ∧ c=1 then 1 else 0) +
  (if i=0 ∧ j=1 ∧ c=2 then -1 else 0) +
  (if j=0 ∧ i=2 ∧ c=1 then 1 else 0) +
  (if j=0 ∧ i=1 ∧ c=2 then -1 else 0)

def shiftedCovector (n : Fin 2) (j : Fin 3) (k : Int) (b : Fin 2) (c : Fin 3) (l : Int) :
    State →L[ℂ] ℂ :=
  if h : n.val ≤ b.val then
    ∑ i : Fin 3, (pairFactor c j i) • stateCoeff (.mode ⟨b.val-n.val,by omega⟩ i (l-k))
  else 0

def driftCovector (n : Fin 2) (j : Fin 3) (k : Int) (b : Fin 2) (c : Fin 3) (l : Int) :
    State →L[ℂ] ℂ :=
  if n=b ∧ j=c ∧ k=l then
    (Complex.I*(k:ℂ)) • stateCoeff .frequency + (n.val:ℂ) • stateCoeff .rate
  else 0

theorem shifted_single (n a b : Fin 2) (j i c : Fin 3) (k t l : Int) :
    shiftedCovector n j k b c l (stateAtom (.mode a i t)) =
      if a.val+n.val=b.val ∧ t+k=l then pairFactor c j i else 0 := by
  unfold shiftedCovector
  split
  next h =>
    simp only [sum_apply,_root_.smul_apply,stateCoeff,stateAtom,lpOneAlg.coeffCLM_apply,
      lpOneAlg.toRealSeq_single,Slot.mode.injEq,smul_eq_mul]
    split_ifs with hr
    · have he : (⟨b.val-n.val,by omega⟩:Fin 2)=a := Fin.ext (by change b.val-n.val=a.val;omega)
      have ht : l-k=t := by omega
      simp [he,ht]
    · by_cases hn : b.val-n.val=a.val
      · have ht : l-k ≠ t := by omega
        simp [ht]
      · have he : (⟨b.val-n.val,by omega⟩:Fin 2)≠a := fun h => hn (congrArg Fin.val h)
        simp [he]
  next h =>
    simp only [_root_.zero_apply,ite_eq_right (show ¬ (a.val+n.val=b.val ∧ t+k=l) by omega)]

private theorem directed_atom (a n b : Fin 2) (i j c : Fin 3) (t k l : Int) :
    rowCoeff (.mode b c l) (atom (.mode a i t) (.mode n j k)) =
      if a.val+n.val=b.val ∧ t+k=l then
        (if i=0 ∧ j=2 ∧ c=1 then 1 else 0) + (if i=0 ∧ j=1 ∧ c=2 then -1 else 0)
      else 0 := by
  by_cases ha : a.val+n.val<2
  · have hlev : b=(⟨a.val+n.val,ha⟩:Fin 2) ↔ a.val+n.val=b.val := by
      rw [Fin.ext_iff];exact eq_comm
    by_cases ht : t+k=l
    · subst l
      by_cases hx : i=0 ∧ j=2
      · obtain ⟨rfl,rfl⟩ := hx
        by_cases he : a.val+n.val=b.val <;> simp [rowCoeff,atom,select,ha,lpOneAlg.toRealSeq_single,hlev,he,show b.val≤1 by omega,Slot.mode.injEq]
      · by_cases hy : i=0 ∧ j=1
        · obtain ⟨rfl,rfl⟩ := hy
          by_cases he : a.val+n.val=b.val <;> simp [rowCoeff,atom,select,ha,lpOneAlg.toRealSeq_single,hlev,he,show b.val≤1 by omega,Slot.mode.injEq]
        · have h1 : ¬(i=0 ∧ j=2 ∧ c=1) := fun h => hx ⟨h.1,h.2.1⟩
          have h2 : ¬(i=0 ∧ j=1 ∧ c=2) := fun h => hy ⟨h.1,h.2.1⟩
          simp [rowCoeff,atom,select,ha,hx,hy,h1,h2]
    · by_cases hx : i=0 ∧ j=2 <;> by_cases hy : i=0 ∧ j=1 <;>
        simp [rowCoeff,atom,select,ha,hx,hy,lpOneAlg.toRealSeq_single,Slot.mode.injEq,ht,Ne.symm ht]
  · have hn : a.val+n.val≠b.val := by omega
    simp [rowCoeff,atom,select,ha,hn]

theorem mode_quadratic_column (n b : Fin 2) (j c : Fin 3) (k l : Int) :
    (rowCoeff (.mode b c l)).comp
      (quadratic.flip (stateAtom (.mode n j k)) + quadratic (stateAtom (.mode n j k))) =
      driftCovector n j k b c l + shiftedCovector n j k b c l := by
  apply lpOneAlg.continuousLinearMap_ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.flip_apply,map_add,
    quadratic_single]
  cases p with
  | frequency | rate =>
    have he : (b=n ∧ c=j ∧ l=k) ↔ n=b ∧ j=c ∧ k=l := by constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁.symm,h₂.symm,h₃.symm⟩
    by_cases hd : n=b ∧ j=c ∧ k=l <;> by_cases hs : n.val≤b.val <;>
      simp [shiftedCovector,hs,driftCovector,hd,atom,select,rowCoeff,stateCoeff,
        lpOneAlg.toRealSeq_single,Slot.mode.injEq,he,sum_apply,smul_apply,add_apply]
  | mode a i t =>
    rw [directed_atom,directed_atom,shifted_single]
    have hd : driftCovector n j k b c l (stateAtom (.mode a i t))=0 := by
      unfold driftCovector
      split <;> simp [stateAtom,stateCoeff,lpOneAlg.toRealSeq_single]
    rw [hd,zero_add]
    rw [add_comm n.val a.val,add_comm k t]
    by_cases h : a.val+n.val=b.val ∧ t+k=l <;> simp [h,pairFactor]; ring
end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
