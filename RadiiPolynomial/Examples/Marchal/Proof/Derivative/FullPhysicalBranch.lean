import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointIdentification
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RootErrorParameter
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.AmplitudeCentre
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PhysicalTrajectoryODE

/-! The real normalized Marchal branch on the entire parameter interval.
The prescribed final fibre is the exact Lagrange endpoint. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem scalar_fibre_read (x : ClosedState) (θ t : ℝ) (j : Fin 10) :
    scalarTimeEval t (fibrePoint θ x.val j)=scalarRealization θ t (x.val j) := by
  change scalarTimeEval t (partialEval θ (x.val j))=
    scalarTimeEval t ((partialEvalAlg θ) (x.val j))
  rw [←partialEvalAlg_readback]
  rfl

theorem amplitude_at_lagrange (x : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6))
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    amplitude x Real.pi=0 := by
  have h := evaluated_root_is_exact_endpoint x hx hRaw
  have hz : exactEndpointFibre 0=0 := rfl
  change (scalarRealization Real.pi 0 (x.val 0)).re=0
  rw [←scalar_fibre_read,h,hz,map_zero,Complex.zero_re]

theorem fibre_coordinate_norm_le (y : Fibre) (j : Fin 10) : ‖y j‖≤‖y‖ := by
  rw [sumNorm]
  exact Finset.single_le_sum (fun k _ => norm_nonneg (y k)) (Finset.mem_univ j)

theorem amplitude_error_lip (x : ClosedState)
    (hX : ‖x-regeneratedCenter‖≤1/19500000)
    (h0 : validatedStep x=0) (θ ψ : ℝ) :
    |(amplitude x θ-amplitude regeneratedCenter θ)-
      (amplitude x ψ-amplitude regeneratedCenter ψ)|≤
      (3/500:ℝ)*|Real.cos θ-Real.cos ψ| := by
  let v := fibrePoint θ (x.val-regeneratedCenter.val)-fibrePoint ψ (x.val-regeneratedCenter.val)
  have hE : (amplitude x θ-amplitude regeneratedCenter θ)-
      (amplitude x ψ-amplitude regeneratedCenter ψ)=(scalarTimeEval 0 (v 0)).re := by
    unfold v
    rw [fibrePoint_sub,fibrePoint_sub]
    change _=(scalarTimeEval 0 ((fibrePoint θ x.val 0-fibrePoint θ regeneratedCenter.val 0)-
      (fibrePoint ψ x.val 0-fibrePoint ψ regeneratedCenter.val 0))).re
    simp only [map_sub,Complex.sub_re,scalar_fibre_read,amplitude,readReal,trajectory]
  rw [hE]
  exact (Complex.abs_re_le_norm _).trans ((norm_scalarTimeEval_le _ _).trans
    ((fibre_coordinate_norm_le v 0).trans (root_fibre_error_lip x hX h0 θ ψ)))

theorem amplitude_global_lower (x : ClosedState)
    (hx : x∈ball regeneratedCenter (1/10^6))
    (hX : ‖x-regeneratedCenter‖≤1/19500000)
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) (θ : ℝ) :
    (573/1000:ℝ)*(1+Real.cos θ) ≤ amplitude x θ := by
  have h0 := validatedStep_of_raw_zero x hRaw
  have hA := amplitude_at_lagrange x hx hRaw
  have hNom := amplitude_centre_divided_lower (Real.cos θ)
    ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hEval (ψ : ℝ) : amplitude regeneratedCenter ψ=amplitudePoly.eval (Real.cos ψ) :=
    amplitude_real_eval ψ
  have hEst := (abs_le.mp (amplitude_error_lip x hX h0 θ Real.pi)).1
  rw [hA,hEval,hEval,Real.cos_pi,sub_neg_eq_add,
    abs_of_nonneg (by linarith [Real.neg_one_le_cos θ])] at hEst
  linarith only [hNom,hEst]

theorem global_coefficient_fibre_lip (x : ClosedState)
    (hX : ‖x-regeneratedCenter‖≤1/19500000)
    (h0 : validatedStep x=0) (θ ψ : ℝ) :
    ‖fibrePoint θ x.val-fibrePoint ψ x.val‖ ≤
      ((3/500:ℝ)+20^2*‖regeneratedCenter‖)*|Real.cos θ-Real.cos ψ| := by
  let c := regeneratedCenter
  have hEq :
      fibrePoint θ x.val-fibrePoint ψ x.val=
        (fibrePoint θ (x.val-c.val)-fibrePoint ψ (x.val-c.val))+
        (fibrePoint θ c.val-fibrePoint ψ c.val) := by
    rw [fibrePoint_sub,fibrePoint_sub]
    abel
  have hDegree (j : Fin 10) : parameterDegree 20 (c.val j) :=
    parameterDegree_regenerated j
  have hErr := root_fibre_error_lip x hX h0 θ ψ
  have hCentre := fibrePoint_error_observation 20 θ ψ c hDegree
  have hMul (m d : ℝ) :
      (3/500)*d+((20:ℕ):ℝ)^2*d*m=((3/500)+20^2*m)*d := by ring
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add hErr hCentre).trans_eq (hMul ‖c‖ _))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
