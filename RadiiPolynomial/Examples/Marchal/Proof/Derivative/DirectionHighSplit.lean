import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearDirection
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactDot
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupColumn
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ModeLayout
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadSplit

/-! The exact principal head of each near input is the marked direction
used in the signed finite test. Outside the head it is zero. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem timeInsert_paramAtom (k n : ℤ) :
    timeInsert k (paramAtom n)=single (k,n) (1:ℂ) := by
  simp [timeInsert,paramAtom]

theorem timedDirection_lane (j : Fin 10) (k n : ℤ) (hs : isSine j=true → 0<k) :
    timeDirection j k n=laneInsert j k (paramAtom n) := by
  have hEq : sineLane j=isSine j := rfl
  by_cases hv : isSine j=true
  · have hk := hs hv
    have hj : j=4∨j=6∨j=8 := of_decide_eq_true hv
    have hm : mirrored j=true := by
      rcases hj with rfl|rfl|rfl <;> decide
    have hd : doubleLane j k=true := by simp [doubleLane,hm,hk.ne']
    have hneg : (single (k,n) (-I):Family)= -single (k,n) I := by
      rw [single_smul (k,n) (-I),single_smul (k,n) I,neg_smul]
    simp [timeDirection,directionAtoms,hv,laneInsert,hd,insertionPhase,analysisPhase,
      hEq,not_lt_of_ge hk.le,hk,timeInsert_paramAtom,gaussianValue,gauss,←single_smul,hneg]
  · by_cases hd : 3 ≤ j.val ∧ j.val ≤ 8 ∧ k≠0
    · have hb : doubleLane j k=true := by
        simp [doubleLane,mirrored,hd.1,hd.2.1,hd.2.2]
      simp [timeDirection,directionAtoms,hv,hd,laneInsert,hb,insertionPhase,analysisPhase,hEq,
        timeInsert_paramAtom,gaussianValue,gauss]
    · have hb : doubleLane j k=false := by
        cases he : doubleLane j k
        · rfl
        · simp only [doubleLane,mirrored,Bool.and_eq_true,decide_eq_true_eq] at he
          exact (hd ⟨he.1.1,he.1.2,he.2⟩).elim
      simp [timeDirection,directionAtoms,hv,hd,laneInsert,hb,insertionPhase,analysisPhase,hEq,
        timeInsert_paramAtom,gaussianValue,gauss]

theorem highProject_timeDirection (j : Fin 10) (k n : ℤ) :
    highProject (timeDirection j k n)=
      if 70<k.natAbs then timeDirection j k n else 0 := by
  have high (m : ℤ) (c : ℂ) :
      highProject (single (m,n) c)=if 70<m.natAbs then single (m,n) c else 0 := by
    rw [highProject,diagCLM_single]
    change single (m,n) ((if 70<m.natAbs then 1 else 0)*c) = _
    split_ifs <;> simp
    exact (single_smul (m,n) (0:ℂ)).trans (zero_smul _ _)
  by_cases h : 70<k.natAbs
  · simp only [h,ite_true]
    unfold timeDirection directionAtoms
    split_ifs <;> simp [high,h]
  · simp only [h,ite_false]
    unfold timeDirection directionAtoms
    split_ifs <;> simp [high,h]

theorem highCLM_inject (j : Fin 10) (v : Family) :
    highCLM (injectL j v)= if j.val<3 then 0 else injectL j (highProject v) := by
  rw [highCLM_apply]
  ext i
  change (if i.val<3 then (0:Family) else highProject (rowProject i (injectL j v))) = _
  rw [project_inject]
  by_cases h : i=j
  · subst i
    by_cases hj : j.val<3 <;> simp [hj]
  · by_cases hj : j.val<3 <;> simp [h,hj]

theorem normed_near_principal (q : Fin nearColumnCount) :
    nearDirection q - highCLM (nearDirection q)=expand (headDirectionMask q.val) := by
  rcases hq : nearLayout[q.val]! with ⟨j,k⟩
  have hN : nearDirection q = injectL j (timeDirection j k 0) := by
    simp [nearDirection,columnDirection,hq]
  rw [hN,highCLM_inject,highProject_timeDirection]
  by_cases hHigh : 70<k.natAbs
  · have hj : ¬j.val<3 := by
      have h := nearEvolutionary q (by simpa only [hq] using hHigh)
      rw [hq] at h
      exact not_lt_of_ge h
    have hM : headDirectionMask q.val=0 := by
      ext i
      have hneq : layout[i.val]!≠nearLayout[q.val]! := by
        intro hs
        have hi := layoutInHead i
        change (layout[i.val]!).2.natAbs ≤ 70 at hi
        rw [hs,hq] at hi
        exact (not_lt_of_ge hi) hHigh
      simp [headDirectionMask,hneq]
    rw [ite_eq_right hj,ite_eq_left hHigh,sub_self,hM,map_zero]
  · have hk : k.natAbs ≤ 70 := not_lt.mp hHigh
    obtain ⟨i,hi⟩ := nearInHead q (by simpa [hq] using hk)
    have hi' := hi.trans hq
    have hPin : injectL j (timeDirection j k 0) =
        (realHeadWeight i:ℂ) • expandCol i (1:Parameters) := by
      have hn : (paramAtom 0:Parameters)=1 := by rw [paramAtom,one_eq_single_zero]
      rw [timedDirection_lane j k 0 (by simpa [hq] using nearSinePositive q),hn,expandCol,hi']
      simp only [ContinuousLinearMap.comp_apply,smul_apply,map_smul,smul_smul]
      rw [Complex.ofReal_inv,mul_inv_cancel₀ (by exact_mod_cast (realHeadWeight_pos i).ne'),
        one_smul]
    have hM : headDirectionMask q.val = injectL i ((realHeadWeight i:ℂ) • (1:Parameters)) := by
      ext l
      have hix : layout[l.val]! = nearLayout[q.val]! ↔ l=i := by
        constructor
        · intro hh
          have ha := (locate_some_iff l j k).mpr (by simp [headKey,headRow,hh,hq])
          have hb := (locate_some_iff i j k).mpr (by simp [headKey,hi'])
          exact Option.some.inj (ha.symm.trans hb)
        · rintro rfl
          exact hi
      by_cases h : l=i
      · subst l
        have hr : layout[i.val]! = nearLayout[q.val]! := hi
        simp [headDirectionMask,hr]
      · have hL : headDirectionMask q.val l=0 := by
          change (if layout[l.val]! = nearLayout[q.val]! then
            ((realHeadWeight l:ℂ) • (1:Parameters)) else 0)=0
          rw [ite_eq_right (fun h' => h (hix.mp h'))]
        have hR : (injectL i ((realHeadWeight i:ℂ) • (1:Parameters))) l=0 := by
          change (Pi.single i ((realHeadWeight i:ℂ) • (1:Parameters)) : Fin activeRows → Parameters) l=0
          rw [Pi.single_eq_of_ne h]
        exact hL.trans hR.symm
    have hExp : expand (injectL i ((realHeadWeight i:ℂ) • (1:Parameters))) =
        (realHeadWeight i:ℂ) • expandCol i (1:Parameters) := by
      rw [expand,sum_apply,Finset.sum_eq_single i]
      · simp
        rfl
      · intro l _ hl
        simp [injectL_apply,hl]
      · simp
    rw [ite_eq_right hHigh,map_zero,ite_self,sub_zero,hPin,hM,hExp]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
