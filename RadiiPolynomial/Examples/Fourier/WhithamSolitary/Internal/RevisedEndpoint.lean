import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveY
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Surjectivity

noncomputable section
open Metric ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def gravityDerivativeBudget : RadiusBudget :=
  { gravityLocalizationBudget with radius := 4/10^7, derivativeDefect := 23/100 }

def capillaryDerivativeBudget : RadiusBudget :=
  { capillaryLocalizationBudget with derivativeDefect := 35/100 }

theorem gravityDerivativeBudget_passes : gravityDerivativeBudget.passes := by
  norm_num [RadiusBudget.passes,gravityDerivativeBudget,gravityLocalizationBudget,
    gravityCoarseBudget,gravityReplayBudget]

theorem capillaryDerivativeBudget_passes : capillaryDerivativeBudget.passes := by
  norm_num [RadiusBudget.passes,capillaryDerivativeBudget,capillaryLocalizationBudget,
    capillaryCoarseBudget,capillaryReplayBudget]

/-- The actual residual and derivative variation bounds are closed.
The only numerical inputs to this endpoint are the two center-defect bounds. -/
theorem paired_waves_of_new_derivative_defects
    (gZ : ‖ContinuousLinearMap.id ℝ GraphState -
      gravityPreconditioner.comp (residualDerivative (-1) gravity_product gravityGraphCenter)‖ ≤
        (gravityDerivativeBudget.derivativeDefect : ℝ))
    (cZ : ‖ContinuousLinearMap.id ℝ GraphState -
      capillaryPreconditioner.comp (residualDerivative 1 capillary_product capillaryGraphCenter)‖ ≤
        (capillaryDerivativeBudget.derivativeDefect : ℝ)) :
    ∃ u ∈ ball gravityGraphCenter (gravityDerivativeBudget.radius : ℝ),
      ∃ v ∈ ball capillaryGraphCenter (capillaryDerivativeBudget.radius : ℝ),
        solvesFourier gravityModel u ∧ solvesFourier capillaryModel v ∧
        (3/20 : ℝ) < graphRealize gravityModel u 0 ∧
        graphRealize capillaryModel v 0 < (-3/10 : ℝ) ∧
        (9/20 : ℝ) < graphRealize gravityModel u 0 - graphRealize capillaryModel v 0 := by
  have gdet := gravity_detects_of_global_defect _ (gZ.trans_lt (by
    norm_num [gravityDerivativeBudget, gravityLocalizationBudget, gravityCoarseBudget, gravityReplayBudget]))
  have cdet := capillary_detects_of_global_defect _ (cZ.trans_lt (by
    norm_num [capillaryDerivativeBudget, capillaryLocalizationBudget, capillaryCoarseBudget, capillaryReplayBudget]))
  let G := waveCertificateOfBounds gravityModel gravity gravityDerivativeBudget gravityGraphCenter
    gravityGraphCenter_realize (-1) gravity_product gravity_residual_encodes gravityPreconditioner
    gdet 300 (by norm_num) gravity_product_bound
    gravity_Y_bound gZ gravity_curvature_budget
  let C := waveCertificateOfBounds capillaryModel capillary capillaryDerivativeBudget capillaryGraphCenter
    capillaryGraphCenter_realize 1 capillary_product capillary_residual_encodes capillaryPreconditioner
    cdet 75 (by norm_num) capillary_product_bound
    capillary_Y_bound cZ capillary_curvature_budget
  obtain ⟨u, hu, huF, _, hobsu⟩ := exists_graph_wave G
    (by norm_num [gravityDerivativeBudget, gravityLocalizationBudget, gravityCoarseBudget, gravityReplayBudget]) (by norm_num [gravityDerivativeBudget, gravityLocalizationBudget, gravityCoarseBudget])
    gravityDerivativeBudget_passes
  obtain ⟨v, hv, hvF, _, hobsv⟩ := exists_graph_wave C
    (by norm_num [capillaryDerivativeBudget, capillaryLocalizationBudget, capillaryCoarseBudget, capillaryReplayBudget]) (by norm_num [capillaryDerivativeBudget, capillaryLocalizationBudget, capillaryCoarseBudget])
    capillaryDerivativeBudget_passes
  have h₁ : |graphRealize gravityModel u 0 - gravity.center 0| ≤ (1/10000 : ℝ) :=
    (hobsu 0).trans (by norm_num [gravityModel, gravityDerivativeBudget, gravityLocalizationBudget, gravityCoarseBudget, gravityReplayBudget])
  have h₂ : |graphRealize capillaryModel v 0 - capillary.center 0| ≤ (1/10000 : ℝ) :=
    (hobsv 0).trans (by norm_num [capillaryModel, capillaryDerivativeBudget, capillaryLocalizationBudget, capillaryCoarseBudget, capillaryReplayBudget])
  have hg : (3/20 : ℝ) < graphRealize gravityModel u 0 := by
    linarith [neg_abs_le (graphRealize gravityModel u 0 - gravity.center 0), gravityCenter_bound]
  have hc : graphRealize capillaryModel v 0 < (-3/10 : ℝ) := by
    linarith [le_abs_self (graphRealize capillaryModel v 0 - capillary.center 0), capillaryCenter_bound]
  exact ⟨u, hu, v, hv, huF, hvF, hg, hc, by linarith⟩

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
