import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveComparison

noncomputable section
open Metric ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def gravityPhysicalB : GraphState →L[ℝ] GraphState :=
  cellOperator (d := (gravity.halfWidth : ℝ)) (by change (0 : ℝ) < 50; norm_num)
    gravityMatrix (fun i => (gravityTail i : ℝ))

def capillaryPhysicalB : GraphState →L[ℝ] GraphState :=
  cellOperator (d := (capillary.halfWidth : ℝ)) (by change (0 : ℝ) < 100; norm_num)
    capillaryMatrix (fun i => (capillaryTail i : ℝ))

theorem gravity_physicalB_norm : ‖gravityPhysicalB‖ ≤ 32 := by
  have h := gravity_preconditioner_norm
  change ‖(-1:ℝ) • spectralAction gravityPhysicalB‖ ≤ 32 at h
  have he : (-1:ℝ) • spectralAction gravityPhysicalB = -spectralAction gravityPhysicalB := by
    ext1 x
    change (-1:ℝ) • (spectralAction gravityPhysicalB x) = -(spectralAction gravityPhysicalB x)
    exact neg_one_smul ℝ (spectralAction gravityPhysicalB x)
  rwa [he,opNorm_neg,spectralAction_norm] at h

theorem capillary_physicalB_norm : ‖capillaryPhysicalB‖ ≤ 25 := by
  have h := capillary_preconditioner_norm
  change ‖(1:ℝ) • spectralAction capillaryPhysicalB‖ ≤ 25 at h
  simpa [norm_smul, Real.norm_eq_abs, spectralAction_norm] using h

theorem gravity_real_defect_of_periodic (hZ :
    ‖ContinuousLinearMap.id ℝ GraphState - gravityPhysicalB.comp
      (ContinuousLinearMap.id ℝ GraphState + gravityTerms.cellActionReal)‖ ≤ 127/1000) :
    ‖ContinuousLinearMap.id ℝ GraphState - gravityPreconditioner.comp
      (residualDerivative (-1) gravity_product gravityGraphCenter)‖ ≤
        (gravityDerivativeBudget.derivativeDefect : ℝ) := by
  have h := localized_derivative_bound (-1:ℝ) (by norm_num) gravityPhysicalB
    gravityTerms.cellActionReal gravity_product gravityGraphCenter
  exact h.trans ((add_le_add hZ
    (mul_le_mul gravity_physicalB_norm gravity_real_localization (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))).trans
      (by norm_num [gravityDerivativeBudget]))

theorem capillary_real_defect_of_periodic (hZ :
    ‖ContinuousLinearMap.id ℝ GraphState - capillaryPhysicalB.comp
      (ContinuousLinearMap.id ℝ GraphState + capillaryTerms.cellActionReal)‖ ≤ 118/1000) :
    ‖ContinuousLinearMap.id ℝ GraphState - capillaryPreconditioner.comp
      (residualDerivative 1 capillary_product capillaryGraphCenter)‖ ≤
        (capillaryDerivativeBudget.derivativeDefect : ℝ) := by
  have h := localized_derivative_bound (1:ℝ) (by norm_num) capillaryPhysicalB
    capillaryTerms.cellActionReal capillary_product capillaryGraphCenter
  exact h.trans ((add_le_add hZ
    (mul_le_mul capillary_physicalB_norm capillary_real_localization (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))).trans
      (by norm_num [capillaryDerivativeBudget]))

theorem paired_waves_of_periodic_defects
    (hg : ‖ContinuousLinearMap.id ℝ GraphState - gravityPhysicalB.comp
      (ContinuousLinearMap.id ℝ GraphState + gravityTerms.cellActionReal)‖ ≤ 127/1000)
    (hc : ‖ContinuousLinearMap.id ℝ GraphState - capillaryPhysicalB.comp
      (ContinuousLinearMap.id ℝ GraphState + capillaryTerms.cellActionReal)‖ ≤ 118/1000) :
    ∃ u ∈ ball gravityGraphCenter (gravityDerivativeBudget.radius : ℝ),
      ∃ v ∈ ball capillaryGraphCenter (capillaryDerivativeBudget.radius : ℝ),
        solvesFourier gravityModel u ∧ solvesFourier capillaryModel v ∧
        (3/20 : ℝ) < graphRealize gravityModel u 0 ∧
        graphRealize capillaryModel v 0 < (-3/10 : ℝ) ∧
        (9/20 : ℝ) < graphRealize gravityModel u 0 - graphRealize capillaryModel v 0 :=
  paired_waves_of_new_derivative_defects (gravity_real_defect_of_periodic hg) (capillary_real_defect_of_periodic hc)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
