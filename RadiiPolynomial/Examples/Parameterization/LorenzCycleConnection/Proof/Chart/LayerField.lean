import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HomologicalTail

import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.UniversalProperty

import Mathlib.Tactic.FinCases

/-! The Lorenz linearization and ordered quadratic forcing on the
three strong Fourier layers, with their sum norm. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Parameterization.HomologicalInverse
open Finset
open scoped ENNReal

variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def stageComponent (i : Fin 3) : Stage ν →L[ℂ] Layer ν :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3=>Layer ν)).toContinuousLinearMap

def stagePack (S : Fin 3→Stage ν→L[ℂ] Layer ν) : Stage ν→L[ℂ] Stage ν :=
  (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3=>Layer ν)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi S)

def stageQuad (x y : Stage ν) : Stage ν := WithLp.toLp 1 ![0,-(x 0*y 2),x 0*y 1]

theorem stageQuad_bound (x y : Stage ν) : ‖stageQuad ν x y‖≤‖x‖*‖y‖ := by
  have hx : ‖x 0‖≤‖x‖ := by
    rw [stage_norm ν]
    exact single_le_sum (fun i _=>norm_nonneg _) (mem_univ 0)
  have hy : ‖y 2‖+‖y 1‖≤‖y‖ := by
    rw [stage_norm ν,Fin.sum_univ_three]
    linarith [norm_nonneg (y 0)]
  rw [stage_norm ν,Fin.sum_univ_three]
  change ‖(0:Layer ν)‖+‖-(x 0*y 2)‖+‖x 0*y 1‖ ≤ _
  rw [norm_zero,zero_add,norm_neg]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [←mul_add]
  exact mul_le_mul hx hy (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

def linearizationMatrix (a : Stage ν) : Fin 3→Fin 3→Layer ν :=
  ![![-10,10,0],![28-a 2,-1,-a 0],![a 1,a 0,-(8/3 : ℂ) • (1 : Layer ν)]]

def linearization (a : Stage ν) : Stage ν→L[ℂ] Stage ν :=
  stagePack ν fun i => ∑ j : Fin 3,
    (mulLeftCLM (𝕜:=ℂ) (linearizationMatrix ν a i j)).comp (stageComponent ν j)

@[simp] theorem linearization_apply (a x : Stage ν) (i : Fin 3) :
    linearization ν a x i=∑ j : Fin 3,linearizationMatrix ν a i j * x j := by
  change (∑ j : Fin 3, (mulLeftCLM (𝕜 := ℂ) (linearizationMatrix ν a i j)).comp
    (stageComponent ν j)) x = _
  simp [ContinuousLinearMap.comp_apply, mulLeftCLM_apply, stageComponent]

theorem linearization_norm_le (a : Stage ν) (C : ℝ) (hC : 0≤C)
    (hc : ∀ j : Fin 3, ∑ i : Fin 3, ‖linearizationMatrix ν a i j‖≤C) :
    ‖linearization ν a‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  rw [stage_norm ν,stage_norm ν]
  calc
    _ = ∑ i : Fin 3, ‖∑ j : Fin 3, linearizationMatrix ν a i j*x j‖ := by
      simp only [linearization_apply]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖linearizationMatrix ν a i j‖*‖x j‖ :=
      sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_mul_le _ _)
    _ ≤ C*(∑ j : Fin 3,‖x j‖) := by
      rw [sum_comm,Finset.mul_sum]
      apply sum_le_sum
      intro j hj
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)

theorem linearization_sub_bound (a b : Stage ν) :
    ‖linearization ν a-linearization ν b‖≤2*‖a-b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h : (linearization ν a-linearization ν b) x=
      stageQuad ν (a-b) x+stageQuad ν x (a-b) := by
    apply (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3=>Layer ν)).injective
    funext i
    change (linearization ν a x-linearization ν b x) i=
      (stageQuad ν (a-b) x+stageQuad ν x (a-b)) i
    simp only [PiLp.sub_apply,PiLp.add_apply,linearization_apply]
    fin_cases i <;> simp [linearizationMatrix,stageQuad,Fin.sum_univ_three,sub_mul,mul_sub] <;> ring
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add (stageQuad_bound ν _ _) (stageQuad_bound ν _ _)).trans_eq ?_)
  ring

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
