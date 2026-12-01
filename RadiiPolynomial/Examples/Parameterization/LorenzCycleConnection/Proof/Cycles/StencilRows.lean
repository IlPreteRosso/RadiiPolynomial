import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnedColumns

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DerivativeModes

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section

abbrev Key := Fin 2 × Fin 201 × Fin 3
private def disp (s : Key) : Int := (s.2.1.val:Int)-100

private theorem filter_sum {K V X : Type*} [AddMonoid X] (l : List K) (f : K → Option V)
    (g : V → X) :
    ((l.filterMap f).map g).sum = (l.map (fun k => ((f k).map g).getD 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : f a <;> simp [h,ih]

private theorem one_selected {K X : Type*} [DecidableEq K] [AddCommMonoid X]
    (l : List K) (q : K) (x : X) (hn : l.Nodup) :
    (l.map (fun i => if i=q then x else 0)).sum = if q∈l then x else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hdis,ht⟩ := List.nodup_cons.mp hn
    by_cases he : i=q
    · subst i;simp [ih ht,hdis]
    · simp [he,Ne.symm he,ih ht]

private theorem key_nodup : stencilKeys.Nodup := by native_decide
private theorem key_mem : ∀ s : Key, s∈stencilKeys := by
  rintro ⟨b,m,c⟩
  simp [stencilKeys]

private def chargeAt (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (q : Slot) (s : Key) : ℂ :=
  if q=.mode s.1 s.2.2 (k+disp s) ∧ ¬(k.natAbs≤100 ∧ (k+disp s).natAbs≤100) then
    (Joff (center o) n j s.1 s.2.2 (disp s):ℂ)/(jacDen:ℂ)
  else 0

private theorem key_coeff (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (q : Slot) (s : Key) :
    ((toInteraction (center o) n j s).map (fun e => rowCoeff q (weakTerm o n j e k))).getD 0 =
      chargeAt o n j k q s := by
  rcases s with ⟨b,m,c⟩
  let d : ℤ := (m.val:ℤ)-100
  have hb := b.isLt
  have hc := c.isLt
  by_cases hz : Joff (center o) n j b c d=0
  · dsimp [d] at hz
    simp [toInteraction,chargeAt,disp,hz]
  · by_cases cut : k.natAbs≤100 ∧ (k+d).natAbs≤100 <;>
      by_cases qr : q=.mode b c (k+d) <;>
      simp [chargeAt,toInteraction,disp,show (m.val:ℤ)-100=d from rfl,hz,weakTerm,cut,outputSlot,
        rowCoeff,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single,qr,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,
        lpOneAlg.toRealSeq_zero]

private theorem as_keys (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (q : Slot) :
    rowCoeff q (weakOff o (.mode n j k)) = (stencilKeys.map (chargeAt o n j k q)).sum := by
  rw [weakOff,stencil_exact,map_list_sum,List.map_map,filter_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact key_coeff o n j k q s

theorem off_gauge_zero (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (q : Slot)
    (hq : q=.frequency ∨ q=.rate) :
    rowCoeff q (weakOff o (.mode n j k)) = 0 := by
  rw [as_keys]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨s,_,rfl⟩:=List.mem_map.mp hz
  rcases hq with rfl | rfl <;> simp [chargeAt]

theorem off_mode_entry (o : Label) (n b : Fin 2) (j c : Fin 3) (k l : Int) :
    rowCoeff (.mode b c l) (weakOff o (.mode n j k)) =
      if k.natAbs≤100 ∧ l.natAbs≤100 then 0
      else (Joff (center o) n j b c (l-k):ℂ)/(jacDen:ℂ) := by
  rw [as_keys]
  by_cases h : (l-k).natAbs≤100
  · let m : Fin 201 := ⟨(l-k+100).toNat,by omega⟩
    let t : Key := (b,m,c)
    have ht : k+disp t=l := by change k+(((l-k+100).toNat:ℤ)-100)=l;omega
    have hdisp : disp t=l-k := by omega
    have unique (s : Key) : Slot.mode b c l = Slot.mode s.1 s.2.2 (k+disp s) ↔ s=t := by
      rcases s with ⟨b',m',c'⟩
      constructor
      · intro hs
        obtain ⟨rfl,rfl,hl⟩ := (by simpa only [Slot.mode.injEq] using hs : b=b' ∧ c=c' ∧ l=k+disp (b',m',c'))
        have hval : m'=m := by
          apply Fin.ext
          change m'.val=(l-k+100).toNat
          change l=k+((m'.val:ℤ)-100) at hl
          omega
        subst m';rfl
      · intro eq
        rw [eq,ht]
    let value : ℂ := if k.natAbs≤100 ∧ l.natAbs≤100 then 0
      else (Joff (center o) n j b c (l-k):ℂ)/(jacDen:ℂ)
    have eq (s : Key) : chargeAt o n j k (.mode b c l) s = if s=t then value else 0 := by
      by_cases he : s=t
      · subst s;rw [chargeAt];simp only [ite_true,hdisp]
        by_cases hh : k.natAbs≤100 ∧ l.natAbs≤100 <;> simp [t,value,hh]
      · simp [chargeAt,unique,he]
    rw [show chargeAt o n j k (.mode b c l) = (fun s => if s=t then value else 0) from funext eq,
      one_selected stencilKeys t value key_nodup,ite_eq_left (key_mem t)]
  · have hz := joff_outside (center o) n j b c (l-k) (by omega)
    simp only [hz,map_zero,zero_div,ite_self]
    apply List.sum_eq_zero
    intro z hm
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp hm
    have hh : l ≠ k+disp s := by
      have hi := s.2.1.isLt
      unfold disp
      omega
    simp [chargeAt,Slot.mode.injEq,hh]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
