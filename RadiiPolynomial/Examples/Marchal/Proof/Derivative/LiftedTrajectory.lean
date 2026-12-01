import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalRawFamily

/-! Read the physical trajectory equations before eliminating the two
unfolding constants. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def trajectoryDifference (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State) (θ : ℝ) (j : Fin 10) (s t : ℝ) : ℂ :=
  trajectory x θ j t-trajectory x θ j (t+s*angle)

theorem trajectory_periodic (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State) (θ : ℝ) (j : Fin 10) :
    Function.Periodic (trajectory x θ j) (2*Real.pi) := by
  have h : trajectory x θ j=realization (toRealSeq (partialEval θ (x j))) := by
    funext t
    exact scalarRealization_readback θ t (x j)
  rw [h]
  exact realization_periodic _

theorem trajectory_constant (x : ClosedState) (θ : ℝ) (j : Fin 10) (hj : j.val<3) (t : ℝ) :
    trajectory (fun i => x.val i) θ j t=trajectory (fun i => x.val i) θ j 0 := by
  have hS := ((mem_iff_marks _).mp x.property).2.2 j
  let c : ℤ→ℂ := toRealSeq (partialEval θ (x.val j))
  have h : ∀ k, k≠0 → c k=0 := by
    intro k hk
    unfold c
    rw [partialEval_coefficient]
    have he : selectTime k (x.val j)=0 := by
      apply ext_toRealSeq
      funext n
      rw [selectTime_coeff,toRealSeq_zero,Pi.zero_apply]
      exact hS k n (by simpa [allowedMode,hj] using hk)
    rw [he,map_zero]
  have ht (t : ℝ) : trajectory (fun i => x.val i) θ j t=c 0 := by
    unfold trajectory
    rw [scalarRealization_readback]
    change realization c t = _
    unfold realization
    rw [tsum_eq_single 0 (fun k hk => by simp [h k hk])]
    simp
  rw [ht,ht]

theorem trajectory_reflection (x : ClosedState) (θ : ℝ) (j : Fin 10)
    (hj : j≠9) (t : ℝ) :
    trajectory (fun i => x.val i) θ j (-t)=
      reflectionSign j*trajectory (fun i => x.val i) θ j t := by
  have hT := ((mem_iff_marks _).mp x.property).2.1 j
  have h : timeReflect (x.val j)=reflectionSign j • x.val j := by
    apply ext_toRealSeq
    funext p
    rw [timeReflect_coeff,toRealSeq_smul]
    simpa only [Pi.smul_apply,smul_eq_mul] using hT p.1 p.2 hj
  unfold trajectory
  rw [←scalarRealization_timeReflect,h,map_smul,smul_eq_mul]

theorem scalarRealization_omega_value (θ t : ℝ) :
    scalarRealization θ t RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=((1-Real.cos θ)/2:ℝ) := by
  have hPair : phase θ 1+phase θ (-1)=2*(Real.cos θ:ℂ) := by
    rw [Complex.ofReal_cos]
    unfold phase Complex.cos
    norm_num
    ring
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  rw [map_sub,map_smul,map_one,map_smul,map_add,scalarRealization_atom,scalarRealization_atom]
  have ht : phase t 0=1 := by simp [phase]
  rw [ht]
  simp only [mul_one,smul_eq_mul,hPair]
  push_cast
  ring

theorem lifted_w_derivative (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hRaw : ∀ j p, rawResidual x j p=0) (θ t : ℝ) :
    HasDerivAt (trajectory x θ 9)
      (-trajectory x θ 2 t - (trajectory x θ 9 t)^3*
        (trajectoryDifference x θ 3 1 t*trajectoryDifference x θ 6 1 t+
          trajectoryDifference x θ 4 1 t*trajectoryDifference x θ 7 1 t+
          trajectory x θ 0 t*trajectoryDifference x θ 5 1 t*trajectoryDifference x θ 8 1 t)) t := by
  have h := physical_evolution_of_raw_zero x hRaw 9 (by decide) θ t
  rw [show tailSwap (9:Fin 10)=9 by decide] at h
  apply h.congr_deriv
  simp [lowerOrder,trajectory,trajectoryDifference,map_add,map_mul,map_pow,
    scalarRealization_delta,sub_eq_add_neg]
  ring

theorem lifted_distance_anchor (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hRaw : ∀ j p, rawResidual x j p=0) (θ : ℝ) :
    (trajectory x θ 9 0)^2*
        ((trajectoryDifference x θ 3 1 0)^2+(trajectoryDifference x θ 4 1 0)^2+
          trajectory x θ 0 0*(trajectoryDifference x θ 5 1 0)^2)=1 := by
  have h := congrArg (fun u : Family => scalarRealization θ 0 u)
    (rawAnchor_zero x hRaw 2 (by decide))
  simp [lowerOrder,map_sub,map_add,map_mul,map_pow,map_zero,map_one,scalarRealization_delta,
    scalarRealization_atTimeZero] at h
  simpa only [trajectory,trajectoryDifference,one_mul,zero_add] using sub_eq_zero.mp h

theorem lifted_v1_derivative (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hRaw : ∀ j p, rawResidual x j p=0) (θ t : ℝ) :
    HasDerivAt (trajectory x θ 6)
      (-trajectory x θ 1 t+(scalarRealization θ t RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega)^2*trajectory x θ 3 t-
        2*scalarRealization θ t RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega*trajectory x θ 7 t-
        (trajectory x θ 9 t)^3*trajectoryDifference x θ 3 1 t-
        (trajectory x θ 9 (-t))^3*trajectoryDifference x θ 3 2 t) t := by
  have h := physical_evolution_of_raw_zero x hRaw 6 (by decide) θ t
  rw [show tailSwap (6:Fin 10)=3 by decide] at h
  apply h.congr_deriv
  have hTwo : scalarRealization θ t (2:Family)=2 := map_ofNat _ _
  simp [lowerOrder,trajectory,trajectoryDifference,map_add,map_mul,map_pow,
    scalarRealization_delta,scalarRealization_timeReflect,sub_eq_add_neg,hTwo]
  ring

theorem lifted_v2_derivative (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hRaw : ∀ j p, rawResidual x j p=0) (θ t : ℝ) :
    HasDerivAt (trajectory x θ 7)
      ((scalarRealization θ t RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega)^2*trajectory x θ 4 t+
        2*scalarRealization θ t RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega*trajectory x θ 6 t-
        (trajectory x θ 9 t)^3*trajectoryDifference x θ 4 1 t-
        (trajectory x θ 9 (-t))^3*trajectoryDifference x θ 4 2 t) t := by
  have h := physical_evolution_of_raw_zero x hRaw 7 (by decide) θ t
  rw [show tailSwap (7:Fin 10)=4 by decide] at h
  apply h.congr_deriv
  have hTwo : scalarRealization θ t (2:Family)=2 := map_ofNat _ _
  simp [lowerOrder,trajectory,trajectoryDifference,map_add,map_mul,map_pow,
    scalarRealization_delta,scalarRealization_timeReflect,sub_eq_add_neg,hTwo]
  ring

theorem lifted_v3_derivative (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hRaw : ∀ j p, rawResidual x j p=0) (θ t : ℝ) :
    HasDerivAt (trajectory x θ 8)
      (-(trajectory x θ 9 t)^3*trajectoryDifference x θ 5 1 t-
        (trajectory x θ 9 (-t))^3*trajectoryDifference x θ 5 2 t) t := by
  have h := physical_evolution_of_raw_zero x hRaw 8 (by decide) θ t
  rw [show tailSwap (8:Fin 10)=5 by decide] at h
  apply h.congr_deriv
  simp [lowerOrder,trajectory,trajectoryDifference,map_add,map_mul,map_pow,
    scalarRealization_delta,scalarRealization_timeReflect,sub_eq_add_neg]
  ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
