import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TrajectoryUnfolding
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointFibreShape

/-! The marked time support supplies the half-turn of the physical
position. The time-reflection marks supply the two planar parities. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry

open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal

noncomputable section

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1 : ℝ) ≤ 11 / 10
  norm_num⟩

theorem timeShift_pi_marked_row (x : ClosedState) (j : Fin 10) :
    timeShift Real.pi (x.val j) = parityMark j • x.val j := by
  apply ext_toRealSeq
  funext p
  rw [timeShift, toRealSeq_diagCLM, toRealSeq_smul, Pi.smul_apply, smul_eq_mul, phase_pi_sign]
  change halfSign p.1 * toRealSeq (x.val j) p = parityMark j * toRealSeq (x.val j) p
  by_cases h : allowedMode j p.1
  · rw [halfSign_of_allowed j p.1 h]
  · have hz := ((mem_iff_marks _).mp x.property).2.2 j p.1 p.2 h
    rw [hz, mul_zero, mul_zero]

theorem trajectory_pi_mark (x : ClosedState) (θ : ℝ) (j : Fin 10) (t : ℝ) :
    trajectory (fun i => x.val i) θ j (t + Real.pi) =
      parityMark j * trajectory (fun i => x.val i) θ j t := by
  unfold trajectory
  rw [← scalarRealization_timeShift, timeShift_pi_marked_row x j, map_smul, smul_eq_mul]

theorem readU_y_periodic (x : ClosedState) (θ : ℝ) :
    Function.Periodic (readU x θ 1) Real.pi := by
  intro t
  have h := trajectory_pi_mark x θ 4 t
  rw [show parityMark (4:Fin 10) = 1 from rfl, one_mul] at h
  exact congrArg Complex.re h

theorem readU_z_antiperiodic (x : ClosedState) (θ : ℝ) :
    Function.Antiperiodic (readU x θ 2) Real.pi := by
  intro t
  have h := trajectory_pi_mark x θ 5 t
  rw [show parityMark (5:Fin 10) = -1 from rfl, neg_one_mul] at h
  change (trajectory (fun i => x.val i) θ 5 (t + Real.pi)).re =
    -(trajectory (fun i => x.val i) θ 5 t).re
  simpa only [Complex.neg_re] using congrArg Complex.re h

theorem readU_y_odd (x : ClosedState) (θ t : ℝ) :
    readU x θ 1 (-t) = -readU x θ 1 t := by
  have h := trajectory_reflection x θ 4 (by decide) t
  rw [show reflectionSign (4:Fin 10) = -1 from rfl, neg_one_mul] at h
  change (trajectory (fun i => x.val i) θ 4 (-t)).re =
    -(trajectory (fun i => x.val i) θ 4 t).re
  simpa only [Complex.neg_re] using congrArg Complex.re h

theorem readU_z_even (x : ClosedState) (θ t : ℝ) :
    readU x θ 2 (-t) = readU x θ 2 t := by
  have h := trajectory_reflection x θ 5 (by decide) t
  rw [show reflectionSign (5:Fin 10) = 1 from rfl, one_mul] at h
  exact congrArg Complex.re h

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
