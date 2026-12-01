import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.PlanarCentreNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CenterFibreReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridModel
import RadiiPolynomial.Examples.Marchal.Proof.Center.TypedTail
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.PlanarReflection

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10
  norm_num⟩

theorem planarCenterInt_sum (j : Fin 10) (k : ℤ) :
    planarCenterInt j k = ∑ n : Fin 41, center j.val k ((n.val:ℤ)-20) := by
  have fold (l : List (Fin 41)) (f : Fin 41→ℤ×ℤ) (u : ℤ×ℤ) :
      l.foldl (fun a n => a+f n) u=u+(l.map f).sum := by
    induction l generalizing u with
    | nil => simp
    | cons n rest ih => simp [ih,add_assoc]
  unfold planarCenterInt
  change (List.finRange 41).foldl (fun a n => a+center j.val k ((n.val:ℤ)-20)) 0 = _
  rw [fold,zero_add,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem planarCenter_coefficient (j : Fin 10) (k : ℤ) (hk : k.natAbs≤70) :
    toRealSeq (partialEval 0 (regenerated j)) k =
      gauss (planarCenterInt j k).1 (planarCenterInt j k).2/(scaleNat:ℂ) := by
  rw [partialEval_regenerated_coeff,ite_eq_left hk,planarCenterInt_sum,
    ←Fin.sum_univ_eq_sum_range (fun n => nominal j (k,(n:ℤ)-20)*phase 0 ((n:ℤ)-20))]
  change _ = gaussAdd (∑ n : Fin 41, _)/(scaleNat:ℂ)
  rw [map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  change nominal j (k,(n.val:ℤ)-20)*phase 0 ((n.val:ℤ)-20) =
    gauss (center j.val k ((n.val:ℤ)-20)).1 (center j.val k ((n.val:ℤ)-20)).2/(scaleNat:ℂ)
  simp [nominal,phase,div_eq_mul_inv,mul_comm]

def planarCentreDenom : ℝ := (scaleNat:ℝ)*10^70

theorem planarCentreDenom_pos : 0<planarCentreDenom := by
  norm_num [planarCentreDenom,scaleNat]

theorem planarCentre_lane_bound (j : Fin 10) :
    ‖partialEval 0 (regenerated j)‖ ≤ (planarCentreLane j:ℝ)/planarCentreDenom := by
  let f := partialEval 0 (regenerated j)
  have hS : 0<(scaleNat:ℝ) := by norm_num [scaleNat]
  change ‖f‖ ≤ _
  rw [norm_eq_tsum]
  rw [tsum_eq_sum (s:=Finset.Icc (-70:ℤ) 70)]
  · unfold planarCentreLane
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    have hK : k.natAbs≤70 := by have := Finset.mem_Icc.mp hk; omega
    rw [norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight]
    change ‖toRealSeq f k‖*(11/10:ℝ)^k.natAbs ≤ _
    have hc : ‖toRealSeq f k‖ ≤
        (((planarCenterInt j k).1.natAbs+(planarCenterInt j k).2.natAbs:ℕ):ℝ)/(scaleNat:ℝ) := by
      rw [show f=partialEval 0 (regenerated j) from rfl,planarCenter_coefficient j k hK,norm_div]
      have hNorm : ‖(scaleNat:ℂ)‖=(scaleNat:ℝ) := by simp
      rw [hNorm]
      exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_add] using (norm_gauss_le
        (planarCenterInt j k).1 (planarCenterInt j k).2)) hS.le
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow]
    have hp : (10:ℝ)^k.natAbs*10^(70-k.natAbs)=10^70 := by
      rw [←pow_add,Nat.add_sub_of_le hK]
    unfold planarCentreDenom
    rw [←hp]
    field_simp
    ring
  · intro k hk
    have hK : ¬k.natAbs≤70 := by
      intro h
      apply hk
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    rw [norm_eq_abs_toReal_mul_weight]
    have hz : toRealSeq f k=0 := by
      unfold f
      rw [partialEval_regenerated_coeff,ite_eq_right hK]
    rw [hz,norm_zero,zero_mul]

theorem planar_centre_reflection_bound :
    ‖planarFlip (fibrePoint 0 regeneratedCenter.val)-fibrePoint 0 regeneratedCenter.val‖ <
      (1/10^15:ℝ) := by
  let c := fibrePoint 0 regeneratedCenter.val
  have h : ‖planarFlip c-c‖ ≤
      2*((planarCentreLane 1:ℝ)+(planarCentreLane 3:ℝ)+(planarCentreLane 6:ℝ))/planarCentreDenom := by
    rw [sumNorm]
    calc
      _ ≤ ∑ j : Fin 10, if j=1 ∨ j=3 ∨ j=6 then
          2*((planarCentreLane j:ℝ)/planarCentreDenom) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        change ‖planarFlip c j-c j‖ ≤ _
        by_cases hj : j=1 ∨ j=3 ∨ j=6
        · rw [planarFlip_apply,ite_eq_left hj,ite_eq_left hj]
          have hc : ‖c j‖ ≤ (planarCentreLane j:ℝ)/planarCentreDenom := planarCentre_lane_bound j
          exact (norm_sub_le _ _).trans (by rw [norm_neg];linarith)
        · simp [planarFlip_apply,hj]
      _ = _ := by
        rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
          Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
          Fin.sum_univ_succ,Fin.sum_univ_succ]
        norm_num
        ring
  have hN : 2*(10^15:ℝ)*(planarCentreTotal:ℝ) < planarCentreDenom := by
    unfold planarCentreDenom
    exact_mod_cast planarCentre_check
  change ‖planarFlip c-c‖ < _
  apply h.trans_lt
  apply (div_lt_iff₀ planarCentreDenom_pos).mpr
  have hCast : (planarCentreTotal:ℝ) =
      (planarCentreLane 1:ℝ)+(planarCentreLane 3:ℝ)+(planarCentreLane 6:ℝ) := by
    simp [planarCentreTotal]
  rw [hCast] at hN
  linarith

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
