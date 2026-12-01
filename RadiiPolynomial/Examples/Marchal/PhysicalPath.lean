import RadiiPolynomial.Examples.Marchal.Face

/-! The marked Marchal branch as a continuous family of physical curves on the time circle. -/
noncomputable section
namespace RadiiPolynomial.Examples.Marchal.PhysicalPath
open RadiiPolynomial.Examples.Marchal.Internal.Geometry RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
open scoped Topology

private instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by change (1:ℝ) ≤ 11/10; norm_num⟩

abbrev Frequency := Set.Icc (0 : ℝ) 1
abbrev TimeCircle := AddCircle (2 * Real.pi)

/-- The canonical representative of a physical frequency in the cosine parameter. -/
def angleOf (ω : Frequency) : ℝ := Real.arccos (1 - 2 * (ω : ℝ))

private theorem cos_angleOf (ω : Frequency) : Real.cos (angleOf ω) = 1 - 2 * (ω : ℝ) :=
  Real.cos_arccos (by linarith [ω.property.2]) (by linarith [ω.property.1])

/-- The Fourier fibre of the marked state at that frequency. -/
def coefficientCurve (x : ClosedState) (ω : Frequency) : Fibre := fibrePoint (angleOf ω) x.val

/-- Passing from the cosine parameter to physical frequency doubles the Lipschitz bound
on the coefficient fibres, since `cos θ = 1 - 2 * Ω`. -/
theorem coefficient_lipschitz (x : ClosedState) {K : ℝ}
    (h : ∀ θ ψ, ‖fibrePoint θ x.val - fibrePoint ψ x.val‖ ≤ K * |Real.cos θ - Real.cos ψ|) :
    LipschitzWith (Real.toNNReal (2*K)) (coefficientCurve x) := by
  apply LipschitzWith.of_dist_le'
  intro ω η
  have H := h (angleOf ω) (angleOf η)
  rw [cos_angleOf, cos_angleOf, show 1-2*(ω:ℝ)-(1-2*(η:ℝ)) = -2*((ω:ℝ)-(η:ℝ)) by ring,
    abs_mul] at H
  change dist (fibrePoint (angleOf ω) x.val) (fibrePoint (angleOf η) x.val) ≤ _
  rw [dist_eq_norm]
  change _ ≤ (2*K) * dist (ω:ℝ) (η:ℝ)
  rw [Real.dist_eq]
  simpa only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ)≤2), mul_left_comm, mul_assoc] using H

private theorem equal_fibre_at_frequency (x : ClosedState) {K : ℝ}
    (h : ∀ θ ψ, ‖fibrePoint θ x.val - fibrePoint ψ x.val‖ ≤ K * |Real.cos θ - Real.cos ψ|)
    (ω : Frequency) (θ : ℝ) (hf : frequency θ = (ω:ℝ)) :
    fibrePoint θ x.val = coefficientCurve x ω := by
  have hc : Real.cos θ = Real.cos (angleOf ω) := by
    rw [cos_angleOf]
    unfold frequency at hf
    linarith
  have H := h θ (angleOf ω)
  rw [hc, sub_self, abs_zero, mul_zero] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

private def realLane (x : ClosedState) (j : Fin 10) (ω : Frequency) : C(TimeCircle, ℝ) :=
  (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ)).comp
    (Fourier.circleLift sourceWeight (coefficientCurve x ω j))

private theorem realLane_apply (x : ClosedState) (j : Fin 10) (ω : Frequency) (t : ℝ) :
    realLane x j ω (t : TimeCircle) = readReal x (angleOf ω) j t := by
  change ((Fourier.circleLift sourceWeight (fibrePoint (angleOf ω) x.val j)) (t : TimeCircle)).re = _
  rw [Fourier.circleLift_apply_coe, ← scalarTimeEval_readback, scalar_fibre_read]
  rfl

private theorem continuous_realLane (x : ClosedState) (j : Fin 10)
    (h : Continuous (coefficientCurve x)) : Continuous (realLane x j) := by
  exact (ContinuousMap.continuous_postcomp _).comp
    ((Fourier.circleLift sourceWeight).continuous.comp ((PiLp.continuous_apply _ _ j).comp h))

private def physicalLane (x : ClosedState) (j : Fin 10) (vertical : Bool)
    (ω : Frequency) : C(TimeCircle, ℝ) :=
  if vertical then Real.sqrt (amplitude x (angleOf ω)) • realLane x j ω else realLane x j ω

private theorem continuous_physicalLane (x : ClosedState) (j : Fin 10) (v : Bool)
    (h : Continuous (coefficientCurve x)) : Continuous (physicalLane x j v) := by
  have h0 : Continuous (fun ω : Frequency => amplitude x (angleOf ω)) := by
    have ev : Continuous (fun f : C(TimeCircle, ℝ) => f ((0 : ℝ) : TimeCircle)) :=
      continuous_eval_const _
    have H := ev.comp (continuous_realLane x 0 h)
    simpa only [Function.comp_def, realLane_apply, amplitude] using H
  cases v
  · exact continuous_realLane x j h
  · exact h0.sqrt.smul (continuous_realLane x j h)

/-- The three physical position loops with the uniform topology on the time circle. -/
def physicalPositions (x : ClosedState) (ω : Frequency) (i : Fin 3) : C(TimeCircle, ℝ) :=
  physicalLane x ⟨i.val+3, by omega⟩ (decide (i=2)) ω

/-- The corresponding physical velocity loops. -/
def physicalVelocities (x : ClosedState) (ω : Frequency) (i : Fin 3) : C(TimeCircle, ℝ) :=
  physicalLane x ⟨i.val+6, by omega⟩ (decide (i=2)) ω

theorem positions_apply (x : ClosedState) (ω : Frequency) (i : Fin 3) (t : ℝ) :
    physicalPositions x ω i (t : TimeCircle) = position x (angleOf ω) i t := by
  by_cases hi : i = 2 <;> simp [physicalPositions, physicalLane, position, scaleVertical,
    hi, verticalScale, realLane_apply, readU, smul_eq_mul]

theorem velocities_apply (x : ClosedState) (ω : Frequency) (i : Fin 3) (t : ℝ) :
    physicalVelocities x ω i (t : TimeCircle) = velocity x (angleOf ω) i t := by
  by_cases hi : i = 2 <;> simp [physicalVelocities, physicalLane, velocity, scaleVertical,
    hi, verticalScale, realLane_apply, readV, smul_eq_mul]

private theorem continuous_physical_family (x : ClosedState) {K : ℝ}
    (h : ∀ θ ψ, ‖fibrePoint θ x.val - fibrePoint ψ x.val‖ ≤ K * |Real.cos θ - Real.cos ψ|) :
    Continuous (physicalPositions x) ∧ Continuous (physicalVelocities x) := by
  have hc := (coefficient_lipschitz x h).continuous
  constructor <;> exact continuous_pi fun i => continuous_physicalLane x _ _ hc

/-- Any representative of a frequency realizes the same physical data. -/
private theorem canonical_rotating_fibre {x : ClosedState} {K : ℝ}
    (hlip : ∀ θ ψ, ‖fibrePoint θ x.val - fibrePoint ψ x.val‖ ≤ K * |Real.cos θ - Real.cos ψ|)
    (ω : Frequency) (θ : ℝ) (hθ : frequency θ = (ω:ℝ))
    (ha : (573/500:ℝ)*(1-(ω:ℝ)) ≤ amplitude x θ)
    (hphys : RotatingFibre ω 1 (verticalScale x θ) (position x θ) (velocity x θ) (readReal x θ 9)) :
    (573/500:ℝ)*(1-(ω:ℝ)) ≤ amplitude x (angleOf ω) ∧
      RotatingFibre ω 1 (verticalScale x (angleOf ω))
        (fun i t => physicalPositions x ω i (t : TimeCircle))
        (fun i t => physicalVelocities x ω i (t : TimeCircle)) (readReal x (angleOf ω) 9) := by
  have hf := equal_fibre_at_frequency x hlip ω θ hθ
  have hr (j : Fin 10) : readReal x θ j = readReal x (angleOf ω) j := by
    funext t
    change (scalarRealization θ t (x.val j)).re = (scalarRealization (angleOf ω) t (x.val j)).re
    rw [← scalar_fibre_read, ← scalar_fibre_read, hf]
    rfl
  have hamp : amplitude x θ = amplitude x (angleOf ω) := congrFun (hr 0) 0
  have hscale : verticalScale x θ = verticalScale x (angleOf ω) := congrArg Real.sqrt hamp
  have hu : readU x θ = readU x (angleOf ω) := funext fun i => hr ⟨i.val+3, by omega⟩
  have hv : readV x θ = readV x (angleOf ω) := funext fun i => hr ⟨i.val+6, by omega⟩
  refine ⟨hamp ▸ ha, ?_⟩
  simpa only [positions_apply, velocities_apply, position, velocity, hscale, hu, hv, hr 9] using hphys

/-- The physical vertical position at time zero. -/
def height (x : ClosedState) (ω : Frequency) : ℝ :=
  physicalPositions x ω 2 ((0 : ℝ) : TimeCircle)

private theorem amplitude_final {x : ClosedState} (h : fibrePoint Real.pi x.val = exactEndpointFibre) :
    amplitude x Real.pi = 0 := by
  have hz : exactEndpointFibre 0 = 0 := rfl
  change (scalarRealization Real.pi 0 (x.val 0)).re = 0
  rw [← scalar_fibre_read, h, hz, map_zero, Complex.zero_re]

private theorem amplitude_observation {x : ClosedState} (θ ψ : ℝ) :
    |amplitude x θ - amplitude x ψ| ≤ ‖fibrePoint θ x.val - fibrePoint ψ x.val‖ := by
  let d := fibrePoint θ x.val - fibrePoint ψ x.val
  have he : (scalarTimeEval 0 (d 0)).re = amplitude x θ - amplitude x ψ := by
    change (scalarTimeEval 0 (fibrePoint θ x.val 0 - fibrePoint ψ x.val 0)).re = _
    rw [map_sub, Complex.sub_re, scalar_fibre_read, scalar_fibre_read]
    rfl
  rw [← he]
  exact (Complex.abs_re_le_norm _).trans ((norm_scalarTimeEval_le _ _).trans (fibre_coordinate_norm_le d 0))

/-- These bounds are in the physical frequency Ω and concern the actual
vertical position at time zero. The constants do not use a slope of √a. -/
private theorem marked_height_order {x : ClosedState} {K : ℝ}
    (hend : fibrePoint Real.pi x.val = exactEndpointFibre)
    (hLip : ∀ θ ψ, ‖fibrePoint θ x.val - fibrePoint ψ x.val‖ ≤ K * |Real.cos θ - Real.cos ψ|)
    (hphys : ∀ ω ∈ Set.Icc (0:ℝ) 1, ∃ θ : ℝ, frequency θ = ω ∧
      (573/500:ℝ)*(1-ω) ≤ amplitude x θ ∧
      RotatingFibre ω 1 (verticalScale x θ) (position x θ) (velocity x θ) (readReal x θ 9)) :
    ∀ ω : Frequency, 0 ≤ height x ω ∧
      (573/500:ℝ)*(1-(ω:ℝ)) ≤ height x ω ^ 2 ∧
      height x ω ^ 2 ≤ (2*K)*(1-(ω:ℝ)) := by
  intro ω
  obtain ⟨θ, hθ, hlower, hrot⟩ := hphys ω ω.property
  obtain ⟨ha, hr⟩ := canonical_rotating_fibre hLip ω θ hθ hlower hrot
  have hz : height x ω = Real.sqrt (amplitude x (angleOf ω)) := hr.verticalAnchor
  have ha0 : 0 ≤ amplitude x (angleOf ω) :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 573/500) (sub_nonneg.mpr ω.property.2)).trans ha
  rw [hz, Real.sq_sqrt ha0]
  refine ⟨Real.sqrt_nonneg _, ha, ?_⟩
  have H := (amplitude_observation (x := x) (angleOf ω) Real.pi).trans (hLip (angleOf ω) Real.pi)
  rw [amplitude_final hend, sub_zero, abs_of_nonneg ha0, cos_angleOf, Real.cos_pi,
    abs_of_nonneg (by linarith [ω.property.2] : 0 ≤ 1-2*(ω:ℝ)-(-1))] at H
  calc
    _ ≤ K * (1-2*(ω:ℝ)-(-1)) := H
    _ = _ := by ring

/-- One marked witness gives a continuous family of periodic positions and velocities in the
uniform norm. Its vertical height at time zero has square-root order as the frequency
approaches one. -/
theorem continuous_branch :
    ∃ x ∈ ball regeneratedCenter (1/10^6), ‖x-regeneratedCenter‖ ≤ 1/19500000 ∧
      coefficientCurve x ⟨1, by constructor <;> norm_num⟩ = exactEndpointFibre ∧
      FigureEightEndpoint x ∧ Continuous (physicalPositions x) ∧ Continuous (physicalVelocities x) ∧
      (∀ (i : Fin 3) (t : ℝ),
        physicalPositions x ⟨0, by constructor <;> norm_num⟩ i (t : TimeCircle) = position x 0 i t ∧
        physicalVelocities x ⟨0, by constructor <;> norm_num⟩ i (t : TimeCircle) = velocity x 0 i t) ∧
      height x ⟨1, by constructor <;> norm_num⟩ = 0 ∧
      (∀ ω : Frequency, 0 ≤ height x ω ∧ (573/500:ℝ)*(1-(ω:ℝ)) ≤ height x ω ^ 2 ∧
        height x ω ^ 2 ≤ 2*((3/500:ℝ)+20^2*‖regeneratedCenter‖)*(1-(ω:ℝ))) ∧
      (∀ ω : Frequency, RotatingFibre ω 1 (verticalScale x (angleOf ω))
          (fun i t => physicalPositions x ω i (t : TimeCircle))
          (fun i t => physicalVelocities x ω i (t : TimeCircle)) (readReal x (angleOf ω) 9)) := by
  obtain ⟨x,hx,herror,hend,hLip,hphysical,hfig⟩ :=
    RadiiPolynomial.Examples.Marchal.branchGoal_iff_author.mp
      RadiiPolynomial.Examples.Marchal.triangle_to_figure_eight
  obtain ⟨hu,hv⟩ := continuous_physical_family x hLip
  have signs := marked_height_order hend hLip hphysical
  refine ⟨x,hx,herror,?_,hfig,hu,hv,?_,?_,signs,?_⟩
  · change fibrePoint (Real.arccos (1-2*(1:ℝ))) x.val = exactEndpointFibre
    rw [show (1:ℝ)-2*1 = -1 by norm_num, Real.arccos_neg_one]
    exact hend
  · intro i t
    simp [positions_apply, velocities_apply, angleOf]
  · let one : Frequency := ⟨1, by constructor <;> norm_num⟩
    have hb := (signs one).2.2
    change height x one ^ 2 ≤ _ * (1-(1:ℝ)) at hb
    rw [sub_self, mul_zero] at hb
    change height x one = 0
    nlinarith [sq_nonneg (height x one)]
  · intro ω
    obtain ⟨θ, hθ, ha, hp⟩ := hphysical ω ω.property
    exact (canonical_rotating_fibre hLip ω θ hθ ha hp).2

end RadiiPolynomial.Examples.Marchal.PhysicalPath
end
