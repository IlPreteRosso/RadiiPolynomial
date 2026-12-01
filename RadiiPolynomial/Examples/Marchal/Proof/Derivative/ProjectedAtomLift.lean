import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ProjectedDirections
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DerivativeShift
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FinalDefectTransfer
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearDirection
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupColumn

/-! A bound on the marked near directions and on all far single modes
bounds the same operator after the closed-state projection. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem ambientProjection_inject (j : Fin 10) (f : Family) :
    ambientProjection (injectL j f)=injectL j (rowStateProjection j f) := by
  ext i
  rw [ambientProjection_apply]
  change rowStateProjection i (rowProject i (injectL j f))=
    rowProject i (injectL j (rowStateProjection j f))
  rw [project_inject,project_inject]
  by_cases h : i=j
  · subst i
    simp
  · simp [h]

theorem allowedProjection_atom (j : Fin 10) (k n : ℤ) :
    allowedProjection j (single (k,n) 1) =
      if allowedMode j k then single (k,n) 1 else 0 := by
  rw [allowedProjection,diagCLM_single]
  change single (k,n) ((if allowedMode j k then 1 else 0)*1) = _
  split_ifs
  · simp
  · rw [zero_mul,single_smul,zero_smul]

theorem reflectParameter_atom (k n : ℤ) (c : ℂ) :
    reflectParameter (single (k,n) c)=single (k,-n) c := by
  rw [single_smul (k,n),map_smul,reflectParameter,autMap_single]
  change c • (single (k,-n) (1:ℂ):Family)=single (k,-n) c
  exact (single_smul (k,-n) c).symm

theorem reflectParameter_timeDirection (j : Fin 10) (k n : ℤ) :
    reflectParameter (timeDirection j k n)=timeDirection j k (-n) := by
  unfold timeDirection
  rw [map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact reflectParameter_atom p.1 n (gaussianValue p.2)

theorem paramProjection_timeDirection (j : Fin 10) (k n : ℤ) :
    paramProjection (timeDirection j k n) =
      (1/2:ℂ) • (timeDirection j k n+timeDirection j k (-n)) := by
  simp [paramProjection,smul_apply,add_apply,reflectParameter_timeDirection]

theorem project_sine_zero (j : Fin 10) (n : ℤ) (hs : isSine j=true) :
    signedTimeProjection j (single (0,n) 1)=0 := by
  have hSin : j=4∨j=6∨j=8 := of_decide_eq_true hs
  have hj : j≠9 := by rintro rfl; norm_num at hSin
  simp [signedTimeProjection_single,hj,reflectionSign,hSin]

theorem ambientShift_nearDirection (q : Fin nearColumnCount) (n : ℤ) :
    ambientShift n (nearDirection q)=columnDirection (nearLayout[q.val]!).1 (nearLayout[q.val]!).2 n := by
  unfold nearDirection columnDirection
  rw [ambientShift_inject,shift_direction,zero_add]

theorem near_bound_all_parameters (z : ℝ)
    (h : ∀ q : Fin nearColumnCount, ‖roundedDefect (nearDirection q)‖ ≤ z*nearWeight q)
    (q : Fin nearColumnCount) (n : ℤ) :
    ‖roundedDefect (columnDirection (nearLayout[q.val]!).1 (nearLayout[q.val]!).2 n)‖ ≤ z*nearWeight q := by
  rw [←ambientShift_nearDirection,shift_roundedDefect]
  have hShift : ‖ambientShift n (roundedDefect (nearDirection q))‖ ≤
      ‖roundedDefect (nearDirection q)‖ := by
    simpa only [one_mul] using
      (ambientShift n).le_of_opNorm_le (norm_ambientShift_le n) (roundedDefect (nearDirection q))
  exact hShift.trans (h q)

theorem projection_atom_from_directions (T : Ambient →L[ℂ] Ambient) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ j : Fin 10, ∀ k n : ℤ, eligibleMode j k →
      ‖T (columnDirection j (representativeMode j k) n)‖ ≤
        z*(((directionAtoms j (representativeMode j k)).length:ℝ)*timeWeight k))
    (j : Fin 10) (k n : ℤ) :
    ‖(T.comp ambientProjection) (injectL j (single (k,n) (1:ℂ)))‖ ≤ z*timeWeight k := by
  rw [ContinuousLinearMap.comp_apply,ambientProjection_inject]
  by_cases ha : allowedMode j k
  · by_cases hs : isSine j=true ∧ k=0
    · obtain ⟨hs,rfl⟩ := hs
      simp only [rowStateProjection,ContinuousLinearMap.comp_apply,allowedProjection_atom,
        ha,ite_true,project_sine_zero j n hs,map_zero,norm_zero]
      exact mul_nonneg hz (PosWeight.weight_nonneg (0:ℤ))
    · have he : eligibleMode j k := ⟨ha,hs⟩
      obtain ⟨c,hc,hcnorm⟩ := signedTimeProjection_direction j k n he
      rw [show rowStateProjection j (single (k,n) 1) =
        paramProjection (signedTimeProjection j (allowedProjection j (single (k,n) 1))) by rfl,
        allowedProjection_atom,ite_eq_left ha,hc,map_smul,paramProjection_timeDirection]
      simp only [map_smul,map_add,norm_smul]
      let m := representativeMode j k
      let l : ℝ := (directionAtoms j m).length
      have hn : ‖((1:ℂ)/2)‖=1/2 := by rw [norm_div,norm_one,norm_two_complex]
      rw [hn]
      have hv := (norm_add_le _ _).trans (add_le_add (h j k n he) (h j k (-n) he))
      change ‖c‖*((1/2:ℝ)*‖T (columnDirection j m n)+T (columnDirection j m (-n))‖) ≤ _
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num))
        (norm_nonneg _)).trans_eq ?_
      change ‖c‖*(1/2*(z*(l*timeWeight k)+z*(l*timeWeight k)))=_
      calc
        _ = (‖c‖*l)*z*timeWeight k := by ring
        _ = _ := by rw [hcnorm,one_mul]
  · simp only [rowStateProjection,ContinuousLinearMap.comp_apply,allowedProjection_atom,
      ha,ite_false,map_zero,norm_zero]
    exact mul_nonneg hz (PosWeight.weight_nonneg k)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
