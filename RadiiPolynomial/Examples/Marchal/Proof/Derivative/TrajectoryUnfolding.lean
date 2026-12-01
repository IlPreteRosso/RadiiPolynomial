import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.LiftedTrajectory
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PositiveDistance
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalRealFamily
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PhysicalGravityPair
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PhysicalBalance

/-! Physical readback of the two unfolding constants from the raw ten-row family. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1250000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem readReal_periodic (x : ClosedState) (θ : ℝ) (i : Fin 10) :
    Function.Periodic (readReal x θ i) (2*Real.pi) :=
  fun t => congrArg Complex.re (trajectory_periodic (fun j => x.val j) θ i t)

theorem readReal_continuous (x : ClosedState) (θ : ℝ) (i : Fin 10) :
    Continuous (readReal x θ i) := by
  have h : readReal x θ i=realRealization (toRealSeq (partialEval θ (x.val i))) := by
    funext t
    change (scalarRealization θ t (x.val i)).re =
      (realization (toRealSeq (partialEval θ (x.val i))) t).re
    rw [scalarRealization_readback]
  rw [h]
  exact continuous_realRealization (WeightedLp.Bilateral.summable_norm_toRealSeq sourceWeight _)

theorem readReal_kinematics (x : ClosedState)
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) (θ : ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (readU x θ i) (readV x θ i t) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (physical_kinematics (fun j => x.val j) hRaw i θ t)

theorem trajectory_eq_real (x : ClosedState) (θ : ℝ)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0)
    (j : Fin 10) (t : ℝ) :
    trajectory (fun i => x.val i) θ j t=(readReal x θ j t:ℂ) := by
  apply Complex.ext
  · rfl
  · exact hReal j θ t

theorem readReal_anchor (x : ClosedState)
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) (θ : ℝ) :
    readU x θ 2 0=1 := by
  exact congrArg Complex.re (physical_u3_anchor (fun i => x.val i) hRaw θ)

theorem readReal_remove_distance (x : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ : ℝ) :
    readReal x θ 2 0=0 ∧ ∀ t, (readReal x θ 9 t)⁻¹^2=
      distanceSquare (readReal x θ 0 0) angle (readU x θ) t := by
  let a := readReal x θ 0 0
  let α := readReal x θ 2 0
  let u := readU x θ
  let v := readV x θ
  let w := readReal x θ 9
  have hE := trajectory_eq_real x θ hReal
  have hA : (w 0)^2*distanceSquare a angle u 0=1 := by
    have h := lifted_distance_anchor (fun j => x.val j) hRaw θ
    unfold trajectoryDifference at h
    rw [show (1:ℝ)*angle=angle by ring] at h
    simp only [hE,zero_add] at h
    have he := congrArg Complex.re h
    have hu₀ (t : ℝ) : u 0 t=readReal x θ 3 t := rfl
    have hu₁ (t : ℝ) : u 1 t=readReal x θ 4 t := rfl
    have hu₂ (t : ℝ) : u 2 t=readReal x θ 5 t := rfl
    simpa only [←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_add,
      ←Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re,distanceSquare,
      shiftedDifference,a,w,zero_add,hu₀,hu₁,hu₂] using he
  have hW (t : ℝ) : HasDerivAt w (-α-(w t)^3*distanceVelocity a angle u v t) t := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (lifted_w_derivative (fun j => x.val j) hRaw θ t)
    apply h.congr_deriv
    rw [Complex.reCLM_apply]
    unfold trajectoryDifference
    rw [trajectory_constant x θ 0 (by decide) t,trajectory_constant x θ 2 (by decide) t]
    simp only [hE,one_mul,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_add,
      ←Complex.ofReal_pow,←Complex.ofReal_neg,Complex.ofReal_re]
    rfl
  exact distance_return_of_kinematics a angle (2*Real.pi) α (by positivity) u v w
    (readReal_kinematics x hRaw θ) hW
    (fun t => (show (0:ℝ)<9/50 by norm_num).trans
      (physical_distance_positive x hx θ t))
    (fun i => readReal_periodic x θ _) (readReal_periodic x θ 9) hA

theorem readReal_threeShift (x : ClosedState) (θ : ℝ) (i : Fin 10) :
    Function.Periodic (readReal x θ i) (3*angle) := by
  have he : 3*angle=(2:ℕ) • (2*Real.pi) := by unfold angle; norm_num; ring
  rw [he]
  exact (readReal_periodic x θ i).nsmul 2

theorem readReal_distance_shift (x : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ t : ℝ) :
    readReal x θ 9 (-t)=readReal x θ 9 (t+2*angle) := by
  let s : Fin 3→ℝ := ![1,-1,1]
  refine positive_distance_reflection_shift (readReal x θ 0 0) angle (readU x θ)
    (readReal x θ 9)
    (fun r => (show (0:ℝ)<9/50 by norm_num).trans (physical_distance_positive x hx θ r))
    (readReal_remove_distance x hx hRaw hReal θ).2 s ?_ ?_ ?_ t
  · intro i
    fin_cases i <;> norm_num [s]
  · intro i r
    let j : Fin 10 := ⟨i.val+3,by omega⟩
    have hj : j≠9 := by intro he; have he' := congrArg Fin.val he; dsimp [j] at he'; omega
    have h := trajectory_reflection x θ j hj r
    rw [trajectory_eq_real x θ hReal j r] at h
    have h' := congrArg Complex.re h
    fin_cases i <;>
      simpa [j,s,reflectionSign,readU,readReal,Fin.isValue,Complex.mul_re] using h'
  · intro i
    exact readReal_threeShift x θ _

def readGravity (x : ClosedState) (θ : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  (readReal x θ 9 t)^3*shiftedDifference angle (readU x θ i) t

theorem readGravity_continuous (x : ClosedState) (θ : ℝ) (i : Fin 3) :
    Continuous (readGravity x θ i) := by
  unfold readGravity shiftedDifference
  exact ((readReal_continuous x θ 9).pow 3).mul
    ((readReal_continuous x θ _).sub
      ((readReal_continuous x θ _).comp (continuous_id.add continuous_const)))

theorem readGravity_periodic (x : ClosedState) (θ : ℝ) (i : Fin 3) :
    Function.Periodic (readGravity x θ i) (2*Real.pi) := by
  intro t
  unfold readGravity shiftedDifference
  rw [show t+2*Real.pi+angle=t+angle+2*Real.pi by ring]
  rw [readReal_periodic,show readU x θ i (t+2*Real.pi)=readU x θ i t
    from readReal_periodic x θ _ t,
    show readU x θ i (t+angle+2*Real.pi)=readU x θ i (t+angle)
    from readReal_periodic x θ _ (t+angle)]

theorem readReal_v1 (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ t : ℝ) :
    HasDerivAt (readV x θ 0)
      (-readReal x θ 1 0+((1-Real.cos θ)/2)^2*readU x θ 0 t
        -2*((1-Real.cos θ)/2)*readV x θ 1 t
        -readGravity x θ 0 t+readGravity x θ 0 (t+2*angle)) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (lifted_v1_derivative (fun i => x.val i) hRaw θ t)
  apply h.congr_deriv
  rw [Complex.reCLM_apply]
  unfold trajectoryDifference
  rw [trajectory_constant x θ 1 (by decide) t,scalarRealization_omega_value]
  have hTwo : (2:ℂ)=((2:ℝ):ℂ) := by norm_num
  simp only [trajectory_eq_real x θ hReal,one_mul,hTwo,←Complex.ofReal_sub,
    ←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_neg,
    Complex.ofReal_re]
  have hG := gravity_reflects_to_translate angle (readU x θ 0) (readReal x θ 9)
    (readReal_threeShift x θ _) (readReal_distance_shift x hx hRaw hReal θ) t
  unfold shiftedDifference at hG
  unfold readGravity shiftedDifference
  have hu (s : ℝ) : readU x θ 0 s=readReal x θ 3 s := rfl
  have hv (s : ℝ) : readV x θ 1 s=readReal x θ 7 s := rfl
  simp only [hu] at hG
  simp only [hu,hv]
  linarith only [hG]

theorem readReal_remove_balance (x : ClosedState) (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0)
    (hReal : ∀ j θ t, (scalarRealization θ t (x.val j)).im=0) (θ : ℝ) :
    readReal x θ 1 0=0 := by
  exact balance_return_of_periodic_integrals (2*Real.pi) (2*angle) (readReal x θ 1 0)
    ((1-Real.cos θ)/2) (by positivity) (readU x θ 0) (readV x θ 0)
    (readV x θ 1) (readU x θ 1) (readGravity x θ 0)
    (readReal_continuous x θ _) (readReal_continuous x θ _) (readGravity_continuous x θ 0)
    (readReal_kinematics x hRaw θ 1) (readReal_periodic x θ _) (readReal_periodic x θ _)
    (readGravity_periodic x θ 0) (physical_u1_mean (fun i => x.val i) hRaw θ)
    (readReal_v1 x hx hRaw hReal θ)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
