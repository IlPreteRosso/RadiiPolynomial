import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceCentrePoly
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridSlope
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceSignTransfer
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreReality
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FiniteRealizationLower
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.WordVariation

/-! The actual verified distance variable is uniformly positive. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier Metric
open scoped BigOperators ComplexConjugate

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem distanceCentre_lower (θ t : ℝ) :
    distanceLower (Real.cos θ) ≤ (scalarRealization θ t (regenerated 9)).re := by
  let c : ℤ→ℂ := toRealSeq (partialEval θ (regenerated 9))
  have hS (k : ℤ) (hk : 70<k.natAbs) : c k=0 := by
    unfold c
    rw [partialEval_regenerated_coeff,ite_eq_right hk.not_ge]
  have hConj : familyConj (regenerated 9)=regenerated 9 := by
    have h := congrArg (fun x : ClosedState => x.val 9) conjState_center
    change familyConj (regenerated 9)=regenerated 9 at h
    exact h
  have hSym (k : ℤ) : ‖c (-k)‖=‖c k‖ := by
    unfold c
    rw [slice_coeff_reality θ (regenerated 9) hConj k,Complex.norm_conj]
  have h := realization_lower_of_finite_modes 70 c hS hSym t
  rw [scalarRealization_readback]
  change distanceLower (Real.cos θ)≤(realization c t).re
  refine le_trans ?_ h
  have h0 : c 0=distancePoly 0 (Real.cos θ) := by
    simpa only [c,Fin.val_zero,Nat.cast_zero] using distanceCentre_coeff θ 0
  have hSum :
      (∑ k ∈ Finset.Icc (1:ℤ) 70, ‖c k‖)=
        ∑ i ∈ distanceTimeModes, ‖distancePoly i (Real.cos θ)‖ := by
    let f : ∀ k ∈ Finset.Icc (1:ℤ) 70, Fin 71 := fun k hk =>
      ⟨k.toNat, by have h := Finset.mem_Icc.mp hk; omega⟩
    refine Finset.sum_bij f ?_ ?_ ?_ ?_
    · intro k hk
      have hi := Finset.mem_Icc.mp hk
      simp [distanceTimeModes,f,show k.toNat≠0 by omega]
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have he := congrArg Fin.val hab
      change a.toNat=b.toNat at he
      omega
    · intro i hi
      have hpos : i.val≠0 := (Finset.mem_filter.mp hi).2
      refine ⟨(i.val:ℤ),Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      apply Fin.ext
      simp [f]
    · intro k hk
      have hpos := (Finset.mem_Icc.mp hk).1
      have hEq : ((f k hk).val:ℤ)=k := by
        change (k.toNat:ℤ)=k
        omega
      have hC := distanceCentre_coeff θ (f k hk)
      rw [hEq] at hC
      exact congrArg norm hC
  rw [h0]
  change distanceLower (Real.cos θ)≤(distancePoly 0 (Real.cos θ)).re -
    2*∑ k ∈ Finset.Icc (1:ℤ) 70, ‖c k‖
  rw [hSum]
  exact le_rfl

theorem physical_distance_positive (x : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6)) (θ t : ℝ) :
    (9/50:ℝ)<(scalarRealization θ t (x.val 9)).re := by
  have hX : ‖x-regeneratedCenter‖≤(1/10^6:ℝ) := by
    exact (by simpa only [mem_ball,dist_eq_norm] using hx :
      ‖x-regeneratedCenter‖<(1/10^6:ℝ)).le
  have hRow : ‖x.val 9-regenerated 9‖ ≤ ‖x-regeneratedCenter‖ := by
    have h := (rowProject 9).le_of_opNorm_le (norm_rowProject_le 9)
      (x.val-regeneratedCenter.val)
    rw [one_mul,map_sub] at h
    exact h
  have hObs0 := (scalarRealization_real_error θ t (x.val 9) (regenerated 9)).trans
    (hRow.trans hX)
  have hObs1 := (abs_le.mp hObs0).1
  have hLow := distanceCentre_lower θ t
  have hObs : distanceLower (Real.cos θ)-(1/10^6:ℝ)≤
      (scalarRealization θ t (x.val 9)).re := by linarith
  have hGrid (j : ℤ) (h₁ : -8≤j) (h₂ : j≤8) : (269/1000:ℝ)≤distanceLower ((j:ℝ)/8) := by
    with_reducible exact le_of_lt (distanceLower_grid j h₁ h₂)
  apply distance_lower_from_parameter_nodes distanceLower hGrid ?_
    (Real.cos θ) _ (Real.neg_one_le_cos _) (Real.cos_le_one _) hObs
  intro s r hs₁ hs₂ hr₁ hr₂
  exact distanceLower_lip s r (abs_le.mpr ⟨hs₁,hs₂⟩) (abs_le.mpr ⟨hr₁,hr₂⟩)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
