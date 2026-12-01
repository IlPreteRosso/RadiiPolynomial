import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleObservation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleField

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleNormLemmas

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier

def indexOf : Slot → Option (Fin dim)
  | .frequency => some ⟨1206,by decide⟩
  | .rate => some ⟨1207,by decide⟩
  | .mode n j k =>
    if hk : k.natAbs ≤ 100 then
      some ⟨sourceIndex n.val j.val k,by
        unfold sourceIndex dim
        have hn:=n.isLt;have hj:=j.isLt
        omega⟩
    else none

theorem index_slot (j : Fin dim) : indexOf (slotOf j) = some j := by
  have hj : j.val<1208 := j.isLt
  unfold slotOf
  split_ifs with a b
  · have hk : (((j.val/3%201:Nat):Int)-100).natAbs ≤ 100 := by omega
    simp only [indexOf,dite_eq_left hk,Option.some.injEq]
    apply Fin.ext
    simp only [sourceIndex]
    omega
  · apply congrArg some;apply Fin.ext; simpa [indexOf] using b.symm
  · apply congrArg some;apply Fin.ext;change 1207=j.val;omega

theorem slot_index {p : Slot} {i : Fin dim} (h : indexOf p=some i) : slotOf i=p := by
  cases p with
  | frequency => simp only [indexOf,Option.some.injEq] at h;subst i; rfl
  | rate => simp only [indexOf,Option.some.injEq] at h;subst i; rfl
  | mode n j k =>
    by_cases hk : k.natAbs ≤ 100
    · have hb : -100 ≤ k ∧ k ≤ 100 := by omega
      simp only [indexOf,dite_eq_left hk,Option.some.injEq] at h
      subst i
      have hn:=n.isLt;have hj:=j.isLt
      have hs : sourceIndex n.val j.val k<1206 := by unfold sourceIndex;omega
      rw [slotOf,ite_eq_left hs,Slot.mode.injEq]
      exact ⟨Fin.ext (by change (sourceIndex n.val j.val k)/603%2=n.val;unfold sourceIndex;omega),
        Fin.ext (by change (sourceIndex n.val j.val k)%3=j.val;unfold sourceIndex;omega),
        by change (((sourceIndex n.val j.val k/3%201:Nat):ℤ)-100)=k; unfold sourceIndex; omega⟩
    · simp [indexOf,hk] at h

theorem w_slot (j : Fin dim) : w (slotOf j)=nu (headK j.val) := by
  by_cases h : j.val<1206
  · simp [slotOf,headK,w,geom,nu,h]
  · by_cases hl:j.val=1206 <;> simp [slotOf,headK,w,nu,h,hl]

theorem degree_slot (j : Fin dim) :
    degree (slotOf j)=((max 1 (headK j.val).natAbs:Nat):ℝ) := by
  by_cases h : j.val<1206
  · simp [slotOf,headK,degree,h]
  · by_cases hl:j.val=1206 <;> simp [slotOf,headK,degree,h,hl]

theorem index_none_mode {n : Fin 2} {j : Fin 3} {k : Int} :
    indexOf (.mode n j k)=none ↔ 100<k.natAbs := by
  by_cases h:k.natAbs≤100 <;> simp [indexOf,h]; omega

theorem headK_range (i : Fin dim) : (headK i.val).natAbs ≤ 100 := by
  unfold headK
  split <;> omega

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
