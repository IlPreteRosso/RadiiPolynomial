import RadiiPolynomial.Examples.Marchal.Proof.Geometry.EndpointData
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.LobeSign
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.CrossingVelocity
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Planarity.Planarity
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Lobes.TwoLobes
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.Lobes.ShiftReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FullPhysicalBranch
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
noncomputable section

theorem physical_at (x:ClosedState) (hx:x∈ball regeneratedCenter (1/10^6)) (hX:‖x-regeneratedCenter‖≤1/19500000)
    (hRaw:∀ j p,rawResidual (fun i=>x.val i) j p=0) (hReal:∀ j θ t,(scalarRealization θ t (x.val j)).im=0) (θ:ℝ) :
    RotatingFibre (frequency θ) 1 (verticalScale x θ) (position x θ) (velocity x θ) (readReal x θ 9) := by
  have hNonneg : 0≤amplitude x θ := (mul_nonneg (by norm_num : 0≤(573/1000:ℝ))
    (by linarith [Real.neg_one_le_cos θ])).trans (amplitude_global_lower x hx hX hRaw θ)
  exact physical_rescale_of_nonneg _ _ hNonneg _ _ _ (coefficient_to_rotating_fibre x hx hRaw hReal θ)

theorem figure_eight_of_root (x:ClosedState) (hx:x∈ball regeneratedCenter (1/10^6)) (hX:‖x-regeneratedCenter‖≤1/19500000)
    (hRaw:∀ j p,rawResidual (fun i=>x.val i) j p=0) (hReal:∀ j θ t,(scalarRealization θ t (x.val j)).im=0) :
    FigureEightEndpoint x := by
  let c:=verticalScale x 0
  have hc : 0<c := by
    apply Real.sqrt_pos.mpr
    have e:=amplitude_global_lower x hx hX hRaw 0
    rw [Real.cos_zero] at e;linarith
  have dyn:=physical_at x hx hX hRaw hReal 0
  have ylaw:Function.Periodic (position x 0 1) Real.pi:=readU_y_periodic x 0
  have zlaw:Function.Antiperiodic (position x 0 2) Real.pi := by
    intro t;change c*readU x 0 2 (t+Real.pi)= -(c*readU x 0 2 t)
    rw [readU_z_antiperiodic x 0 t,mul_neg]
  constructor
  · intro t
    obtain ⟨hp,hv⟩:=zero_frequency_physical_lanes x hX hRaw t
    exact ⟨congrArg Complex.re hp,congrArg Complex.re hv⟩
  · have evenZ (t:ℝ) : position x 0 2 (-t)=position x 0 2 t := by
      change c*readU x 0 2 (-t)=c*readU x 0 2 t
      rw [readU_z_even]
    refine two_simple_lobes _ _ _ _ (dyn.kinematics 1) (dyn.kinematics 2)
      (readU_y_odd x 0) evenZ ylaw zlaw ?_ ?_
    · intro t ht;exact mul_pos hc (first_lobe_z_pos x hX t ht)
    · intro t ht
      change readU x 0 1 t*(c*readV x 0 2 t)-(c*readU x 0 2 t)*readV x 0 1 t<0
      rw [show readU x 0 1 t*(c*readV x 0 2 t)-(c*readU x 0 2 t)*readV x 0 1 t =
        c*(readU x 0 1 t*readV x 0 2 t-readU x 0 2 t*readV x 0 1 t) by ring]
      exact mul_neg_of_pos_of_neg hc (angular_rate_first_lobe x hX hRaw t ht)
  · obtain ⟨hy,hz⟩:=root_crossing_speeds x hX
    exact transverse_crossing _ _ _ _ (dyn.kinematics 1) (dyn.kinematics 2) ylaw zlaw
      (show readV x 0 1 (Real.pi/2)≠0 by linarith) (mul_ne_zero hc.ne' (by linarith : readV x 0 2 (Real.pi/2)≠0))

theorem triangle_to_figure_eight :
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      ‖x-regeneratedCenter‖≤1/19500000 ∧
      fibrePoint Real.pi x.val=exactEndpointFibre ∧
      (∀ θ ψ, ‖fibrePoint θ x.val-fibrePoint ψ x.val‖ ≤
        ((3/500:ℝ)+20^2*‖regeneratedCenter‖)*|Real.cos θ-Real.cos ψ|) ∧
      (∀ ω∈Set.Icc (0:ℝ) 1, ∃ θ:ℝ,frequency θ=ω ∧
        (573/500:ℝ)*(1-ω)≤amplitude x θ ∧
        RotatingFibre ω 1 (verticalScale x θ) (position x θ) (velocity x θ) (readReal x θ 9)) ∧
      FigureEightEndpoint x := by
  obtain ⟨x,hx,hX,hRaw,hReal⟩:=global_real_coefficient_family
  refine ⟨x,hx,hX,evaluated_root_is_exact_endpoint x hx hRaw,
    global_coefficient_fibre_lip x hX (validatedStep_of_raw_zero x hRaw),?_,
    figure_eight_of_root x hx hX hRaw hReal⟩
  intro ω hω
  let θ := Real.arccos (1-2*ω)
  have hcos : Real.cos θ=1-2*ω := Real.cos_arccos (by linarith [hω.2]) (by linarith [hω.1])
  have hω':frequency θ=ω := by unfold frequency;rw [hcos];ring
  have ha:=amplitude_global_lower x hx hX hRaw θ
  rw [hcos] at ha
  refine ⟨θ,hω',by linarith only [ha],?_⟩
  rw [←hω'];exact physical_at x hx hX hRaw hReal θ
end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
