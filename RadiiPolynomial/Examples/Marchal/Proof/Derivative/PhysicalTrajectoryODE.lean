import RadiiPolynomial.Examples.Marchal.Proof.Family.Physical
import RadiiPolynomial.Examples.Marchal.Proof.Family.Physical
import RadiiPolynomial.Examples.Marchal.Proof.Family.Physical
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TrajectoryUnfolding

/-! The verified branch solves the real three-body equations in the
rescaled vertical coordinate. A separate amplitude sign yields the
ordinary rotating-coordinate trajectory through the real square root. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem frequency_mem (θ : ℝ) : frequency θ∈Set.Icc (0:ℝ) 1 := by
  unfold frequency
  exact ⟨by linarith [Real.cos_le_one θ],by linarith [Real.neg_one_le_cos θ]⟩

theorem readReal_v2 (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ t : ℝ) :
    HasDerivAt (readV x θ 1)
      ((frequency θ)^2*readU x θ 1 t + 2*frequency θ*readV x θ 0 t
        -readGravity x θ 1 t+readGravity x θ 1 (t+2*angle)) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (lifted_v2_derivative (fun i => x.val i) hRaw θ t)
  apply h.congr_deriv
  rw [Complex.reCLM_apply]
  unfold trajectoryDifference
  rw [scalarRealization_omega_value]
  have hTwo : (2:ℂ)=((2:ℝ):ℂ) := by norm_num
  simp only [trajectory_eq_real x θ hReal,one_mul,hTwo,←Complex.ofReal_sub,
    ←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_pow,Complex.ofReal_re]
  have hG := gravity_reflects_to_translate angle (readU x θ 1) (readReal x θ 9)
    (readReal_threeShift x θ _) (readReal_distance_shift x hx hRaw hReal θ) t
  unfold shiftedDifference at hG
  unfold readGravity shiftedDifference frequency
  have hu (s : ℝ) : readU x θ 1 s=readReal x θ 4 s := rfl
  have hv (s : ℝ) : readV x θ 0 s=readReal x θ 6 s := rfl
  simp only [hu] at hG
  simp only [hu,hv]
  linarith only [hG]

theorem readReal_v3 (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ t : ℝ) :
    HasDerivAt (readV x θ 2)
      (-readGravity x θ 2 t+readGravity x θ 2 (t+2*angle)) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (lifted_v3_derivative (fun i => x.val i) hRaw θ t)
  apply h.congr_deriv
  rw [Complex.reCLM_apply]
  unfold trajectoryDifference
  simp only [trajectory_eq_real x θ hReal,one_mul,←Complex.ofReal_sub,←Complex.ofReal_mul,
    ←Complex.ofReal_pow,←Complex.ofReal_neg,Complex.ofReal_re]
  have hG := gravity_reflects_to_translate angle (readU x θ 2) (readReal x θ 9)
    (readReal_threeShift x θ _) (readReal_distance_shift x hx hRaw hReal θ) t
  unfold shiftedDifference at hG
  unfold readGravity shiftedDifference
  have hu (s : ℝ) : readU x θ 2 s=readReal x θ 5 s := rfl
  simp only [hu] at hG ⊢
  linarith only [hG]

theorem RotatingFibre.inverseDistance {ω a z₀ : ℝ} {u v : Fin 3→ℝ→ℝ} {w : ℝ→ℝ}
    (h : RotatingFibre ω a z₀ u v w) (t : ℝ) :
    w t=(Real.sqrt (distanceSquare a angle u t))⁻¹ := by
  have hw : 0<w t := (show (0:ℝ)<9/50 by norm_num).trans (h.distancePositive t)
  rw [←h.distanceIdentity t,Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hw),inv_inv]

theorem physical_rescale_of_nonneg (ω a : ℝ) (ha : 0≤a)
    (u v : Fin 3→ℝ→ℝ) (w : ℝ→ℝ)
    (h : ScaledRotatingFibre ω a u v w) :
    RotatingFibre ω 1 (Real.sqrt a)
      (scaleVertical (Real.sqrt a) u) (scaleVertical (Real.sqrt a) v) w := by
  refine ⟨?_,?_,h.distancePeriodic,h.distancePositive,?_,?_,?_,?_,?_,?_⟩
  · intro i t
    by_cases hi : i=2
    · subst i
      simpa only [scaleVertical,ite_true] using congrArg (Real.sqrt a*·) (h.positionPeriodic 2 t)
    · simpa only [scaleVertical,ite_eq_right hi] using h.positionPeriodic i t
  · intro i t
    by_cases hi : i=2
    · subst i
      simpa only [scaleVertical,ite_true] using congrArg (Real.sqrt a*·) (h.velocityPeriodic 2 t)
    · simpa only [scaleVertical,ite_eq_right hi] using h.velocityPeriodic i t
  · intro t
    rw [h.distanceIdentity]
    unfold distanceSquare shiftedDifference scaleVertical
    norm_num
    have he (s t : ℝ) :
        (Real.sqrt a*s-Real.sqrt a*t)^2=a*(s-t)^2 := by
      rw [←mul_sub,mul_pow,Real.sq_sqrt ha]
    rw [he]
  · simp [scaleVertical,h.verticalAnchor]
  · intro i t
    by_cases hi : i=2
    · simpa only [scaleVertical,hi,ite_true] using
        (h.kinematics i t).const_mul (Real.sqrt a)
    · simpa only [scaleVertical,hi,ite_false] using h.kinematics i t
  · intro t
    simpa [scaleVertical,shiftedDifference] using h.accelerationOne t
  · intro t
    simpa [scaleVertical,shiftedDifference] using h.accelerationTwo t
  · intro t
    have hd := (h.accelerationThree t).const_mul (Real.sqrt a)
    apply hd.congr_deriv
    simp [shiftedDifference,scaleVertical]
    ring

theorem coefficient_to_rotating_fibre (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ : ℝ) :
    ScaledRotatingFibre (frequency θ) (readReal x θ 0 0)
      (readU x θ) (readV x θ) (readReal x θ 9) := by
  refine ⟨fun i => readReal_periodic x θ _,fun i => readReal_periodic x θ _,
    readReal_periodic x θ 9, physical_distance_positive x hx θ,
    (readReal_remove_distance x hx hRaw hReal θ).2, readReal_anchor x hRaw θ,
    readReal_kinematics x hRaw θ, ?_, ?_, ?_⟩
  · intro t
    simpa only [readReal_remove_balance x hx hRaw hReal θ,neg_zero,zero_add,readGravity,frequency] using
      readReal_v1 x hx hRaw hReal θ t
  · intro t
    exact readReal_v2 x hx hRaw hReal θ t
  · intro t
    simpa only [readGravity,neg_mul] using readReal_v3 x hx hRaw hReal θ t

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
