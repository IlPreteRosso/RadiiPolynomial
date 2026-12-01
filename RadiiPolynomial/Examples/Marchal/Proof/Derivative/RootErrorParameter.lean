import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParameterDegreeStep
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ChebParameterLipschitz
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreStepNatural
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalRealFamily

/-! The fibre error of the verified root is Lipschitz in the real
Chebyshev argument. The Lipschitz estimate uses only the finite degree
of a returned test displacement, with arbitrary time support. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Metric
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

theorem fibrePoint_error_observation (N : ℕ) (θ ψ : ℝ) (z : ClosedState)
    (h : ∀ j, parameterDegree N (z.val j)) :
    ‖fibrePoint θ z.val-fibrePoint ψ z.val‖≤
      (N:ℝ)^2*|Real.cos θ-Real.cos ψ| * ‖z‖ := by
  rw [sumNorm]
  change (∑ j : Fin 10, ‖partialEval θ (z.val j)-partialEval ψ (z.val j)‖)≤
    (N:ℝ)^2*|Real.cos θ-Real.cos ψ| * ‖z.val‖
  rw [sumNorm z.val,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact partialEval_parameter_lipschitz N θ ψ _ (h j)
    ((reflectParameter_fix _).mpr (((mem_iff_marks _).mp z.property).1 j))

theorem root_fibre_error_lip (x : ClosedState)
    (hX : ‖x-regeneratedCenter‖≤1/19500000)
    (h0 : validatedStep x=0) (θ ψ : ℝ) :
    ‖fibrePoint θ (x.val-regeneratedCenter.val)-
      fibrePoint ψ (x.val-regeneratedCenter.val)‖≤(3/500:ℝ)*|Real.cos θ-Real.cos ψ| := by
  let c := regeneratedCenter
  let e (φ : ℝ) := fibrePoint φ (x.val-c.val)
  let U (φ : ℝ) := centredLift φ (fibrePoint φ x.val) (fibrePoint_marks φ x)
  let M (φ : ℝ) := stepNewton (U φ)-c
  let δ : ℝ := 1/19500000
  let q : ℝ := 161/200
  have hE (φ : ℝ) : ‖e φ‖≤δ := (norm_fibrePoint_le _ _).trans hX
  have hU (φ : ℝ) : U φ∈ball c (1/10^6) := by
    unfold U
    rw [mem_ball,dist_eq_norm,norm_centredLift_error,←fibrePoint_sub]
    exact (hE φ).trans_lt (by norm_num [δ])
  have hUsub (a b : ℝ) : ‖U a-U b‖=‖e a-e b‖ := by
    change ‖(c.val+insertFibre (fibrePoint a x.val-fibrePoint a c.val))-
      (c.val+insertFibre (fibrePoint b x.val-fibrePoint b c.val))‖=_
    rw [add_sub_add_left_eq_sub,←insertFibre_sub,norm_insertFibre,←fibrePoint_sub,←fibrePoint_sub]
  have hUc (φ : ℝ) : ‖U φ-c‖=‖e φ‖ := by
    unfold U
    rw [norm_centredLift_error,←fibrePoint_sub]
  have hSte (φ : ℝ) : fibrePoint φ (validatedStep (U φ)).val=0 := by
    ext j
    have he (j : Fin 10) : partialEval φ ((U φ).val j)=partialEval φ (x.val j) :=
      congrArg (fun f : Fibre => f j)
        (fibrePoint_centredLift φ (fibrePoint φ x.val) (fibrePoint_marks φ x))
    change partialEval φ (stepAmbient (U φ).val j)=0
    rw [stepAmbient_fibre_congr φ _ _ he j]
    have h := congrArg (fun z : ClosedState => z.val j) h0
    change stepAmbient x.val j=0 at h
    rw [h,map_zero]
  have hEval (φ : ℝ) : fibrePoint φ (M φ).val=e φ := by
    change fibrePoint φ (((U φ).val-(validatedStep (U φ)).val)-c.val)=_
    rw [fibrePoint_sub,fibrePoint_sub,hSte,sub_zero]
    dsimp only [U]
    rw [fibrePoint_centredLift,←fibrePoint_sub]
  have hY : ‖stepNewton c-c‖≤(1/10^8:ℝ) := by
    simpa only [stepNewton,sub_sub_cancel_left,norm_neg,validatedStep_center,c] using literal_Y_state.le
  have hM (φ : ℝ) : ‖M φ‖≤δ := by
    have hStep := stepNewton_lip (U φ) c (hU φ) (mem_ball_self (by norm_num))
    rw [hUc] at hStep
    unfold M
    have hEq : stepNewton (U φ)-c=(stepNewton (U φ)-stepNewton c)+(stepNewton c-c) := by abel
    rw [hEq]
    refine (norm_add_le _ _).trans ((add_le_add hStep hY).trans ?_)
    have hh := hE φ
    norm_num [δ] at hh ⊢
    linarith
  have hNom (j : Fin 10) : parameterDegree 140 ((M ψ).val j) := by
    change parameterDegree 140 (((U ψ).val j-stepAmbient (U ψ).val j)-c.val j)
    have hDegree := parameterDegree_centredLift ψ (fibrePoint ψ x.val) (fibrePoint_marks ψ x)
    have hC : parameterDegree 140 (c.val j) :=
      parameterDegree_mono (parameterDegree_regenerated j) (by decide)
    exact parameterDegree_sub (parameterDegree_sub (parameterDegree_mono (hDegree j) (by decide))
      (parameterDegree_step (U ψ).val hDegree j)) hC
  have hFirst : ‖fibrePoint θ ((M θ).val-(M ψ).val)‖≤q*‖e θ-e ψ‖ := by
    refine (norm_fibrePoint_le _ _).trans ?_
    change ‖M θ-M ψ‖≤_
    unfold M
    rw [sub_sub_sub_cancel_right]
    exact (stepNewton_lip (U θ) (U ψ) (hU θ) (hU ψ)).trans_eq (congrArg (q*·) (hUsub θ ψ))
  have hSecond :=
    fibrePoint_error_observation 140 θ ψ (M ψ) hNom
  have hSec : ‖fibrePoint θ (M ψ).val-fibrePoint ψ (M ψ).val‖≤
      140^2*|Real.cos θ-Real.cos ψ| * δ :=
    hSecond.trans (mul_le_mul_of_nonneg_left (hM ψ) (by positivity))
  have hDiff : e θ-e ψ=fibrePoint θ ((M θ).val-(M ψ).val)+
      (fibrePoint θ (M ψ).val-fibrePoint ψ (M ψ).val) := by
    rw [fibrePoint_sub,hEval,hEval]
    abel
  have hNorm : ‖e θ-e ψ‖≤q*‖e θ-e ψ‖+140^2*|Real.cos θ-Real.cos ψ| * δ := by
    calc
      _ = ‖fibrePoint θ ((M θ).val-(M ψ).val)+
          (fibrePoint θ (M ψ).val-fibrePoint ψ (M ψ).val)‖ := congrArg norm hDiff
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hFirst hSec)
  have hN : ‖e θ-e ψ‖≤(3/500:ℝ)*|Real.cos θ-Real.cos ψ| := by
    have hAbs := abs_nonneg (Real.cos θ-Real.cos ψ)
    norm_num [q,δ] at hNorm ⊢
    linarith only [hNorm,hAbs]
  exact hN

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
