import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LocalizedGraphY
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GravityMoment
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryMoment
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GravityFinite
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryFinite

noncomputable section
open MeasureTheory ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem exp_subdivision_slack : Real.exp (-25 : ℝ) ≤ 1/1000 := by
  rw [Real.exp_neg,← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have he : 1000 ≤ Real.exp (25 : ℝ) := by
    rw [show (25 : ℝ) = (25 : ℕ)*(1 : ℝ) by norm_num, Real.exp_natCast_mul]
    refine (by norm_num : (1000 : ℝ) ≤ 2^25).trans (pow_le_pow_left₀ (by norm_num) ?_ _)
    linarith [Real.add_one_le_exp 1]
  linarith

theorem gravity_residual_line_norm :
    ‖gravity_residual gravityGraphCenter‖ ≤ (82/10^10 : ℝ) := by
  have hm : (∫ t in Set.Ioo (-(gravity.halfWidth : ℝ)) gravity.halfWidth,
    Real.exp (2*(1/2 : ℝ)*(t-gravity.halfWidth))*(twiceInterior gravity t)^2) ≤ (102/10^22 : ℝ) := by
    have h := weighted_twice_moment_le gravity (by decide) (1/2) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 102/10^22) gravity_liftedMoment_le
    push_cast at h
    exact h
  have h := graph_residual_of_localized_data gravityModel gravity gravityGraphCenter
    gravityGraphCenter_realize gravity_hasSymbolGap (by decide) archive_projectionChecks.1
    (by change 0 ≤ 4/Real.pi^2; positivity) (by norm_num [gravityModel])
    (by change (0:ℝ) = ((0:ℚ):ℝ); norm_num) (by change (11/10 : ℝ) = ((11/10 : ℚ) : ℝ); norm_num) gravity_liftMode_exact gravity_residual_encodes
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 102/10^22)
    (by rw [show -(1/2 : ℝ)*(gravity.halfWidth : ℝ) = -25 by
      change -(1/2 : ℝ)*50 = -25
      norm_num]; exact exp_subdivision_slack) gravityKernel hm
    gravity_finite_residual_bound
  refine h.trans ?_
  rw [show 2*(gravity.halfWidth : ℝ) = 100 by change 2*(50 : ℝ) = 100; norm_num]
  change Real.sqrt ((101/100)*(2/(1/2))*((4 : ℝ)^2*100*(102/10^22))) +
    Real.sqrt (100*(1/10^24 : ℝ)) ≤ _
  have h₁ : Real.sqrt ((101/100)*(2/(1/2))*((4 : ℝ)^2*100*(102/10^22))) ≤ (818/10^11 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h₂ : Real.sqrt (100*(1/10^24 : ℝ)) ≤ (1/10^11 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

theorem capillary_residual_line_norm :
    ‖capillary_residual capillaryGraphCenter‖ ≤ (29/10^9 : ℝ) := by
  have hm : (∫ t in Set.Ioo (-(capillary.halfWidth : ℝ)) capillary.halfWidth,
    Real.exp (2*(1/4 : ℝ)*(t-capillary.halfWidth))*(twiceInterior capillary t)^2) ≤ (140/10^22 : ℝ) := by
    have h := weighted_twice_moment_le capillary (by decide) (1/4) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 140/10^22) capillary_liftedMoment_le
    push_cast at h
    exact h
  have h := graph_residual_of_localized_data capillaryModel capillary capillaryGraphCenter
    capillaryGraphCenter_realize capillary_hasSymbolGap (by decide) archive_projectionChecks.2
    (by norm_num [capillaryModel]) (by norm_num [capillaryModel])
    rfl (by change (4/5 : ℝ) = ((4/5 : ℚ) : ℝ); norm_num) capillary_liftMode_exact capillary_residual_encodes
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 140/10^22)
    (by rw [show -(1/4 : ℝ)*(capillary.halfWidth : ℝ) = -25 by
      change -(1/4 : ℝ)*100 = -25
      norm_num]; exact exp_subdivision_slack) capillaryKernel hm
    capillary_finite_residual_bound
  refine h.trans ?_
  rw [show 2*(capillary.halfWidth : ℝ) = 200 by change 2*(100 : ℝ) = 200; norm_num]
  change Real.sqrt ((101/100)*(2/(1/4))*((6 : ℝ)^2*200*(140/10^22))) +
    Real.sqrt (200*(1/10^24 : ℝ)) ≤ _
  have h₁ : Real.sqrt ((101/100)*(2/(1/4))*((6 : ℝ)^2*200*(140/10^22))) ≤ (288/10^10 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h₂ : Real.sqrt (200*(1/10^24 : ℝ)) ≤ (1/10^10 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

def gravityLocalizationBudget : RadiusBudget :=
  { gravityCoarseBudget with residual := 263/10^9 }

def capillaryLocalizationBudget : RadiusBudget :=
  { capillaryCoarseBudget with residual := 73/10^8 }

theorem gravity_Y_bound :
    ‖gravityPreconditioner (gravity_residual gravityGraphCenter)‖ ≤
      (gravityLocalizationBudget.residual : ℝ) := by
  rw [show (gravityLocalizationBudget.residual : ℝ) = (263/10^9 : ℝ) by norm_num [gravityLocalizationBudget]]
  refine (gravityPreconditioner.le_opNorm _).trans ?_
  have h := mul_le_mul gravity_preconditioner_norm gravity_residual_line_norm
    (norm_nonneg _) (by norm_num : 0 ≤ (32 : ℝ))
  exact h.trans (by norm_num)

theorem capillary_Y_bound :
    ‖capillaryPreconditioner (capillary_residual capillaryGraphCenter)‖ ≤
      (capillaryLocalizationBudget.residual : ℝ) := by
  rw [show (capillaryLocalizationBudget.residual : ℝ) = (73/10^8 : ℝ) by norm_num [capillaryLocalizationBudget]]
  refine (capillaryPreconditioner.le_opNorm _).trans ?_
  have h := mul_le_mul capillary_preconditioner_norm capillary_residual_line_norm
    (norm_nonneg _) (by norm_num : 0 ≤ (25 : ℝ))
  exact h.trans (by norm_num)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
