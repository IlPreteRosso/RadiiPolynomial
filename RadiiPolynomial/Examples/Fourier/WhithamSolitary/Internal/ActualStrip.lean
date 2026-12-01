import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.StripGap
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryGap

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem gravity_localizationSymbols_analytic {z : ℂ} (hz : |z.im| ≤ (1/2 : ℝ)) :
    AnalyticAt ℂ (zerothStripSymbol gravityModel) z ∧
    AnalyticAt ℂ (firstStripSymbol gravityModel) z ∧ AnalyticAt ℂ (secondStripSymbol gravityModel) z := by
  have hn : gravityModel.lift * (1/2)^2 < 1 := by
    change 4/Real.pi^2*(1/2)^2 < 1
    have hp : 0 < Real.pi^2 := by positivity
    field_simp
    nlinarith [Real.pi_gt_three]
  have hgap : dispersionRoot 0 z ≠ ((11/10 : ℝ) : ℂ) := by
    have h := gravity_complex_gap hz
    intro he
    push_cast at he
    rw [he, sub_self, norm_zero] at h
    norm_num at h
  exact localizationSymbols_analytic gravityModel (by norm_num [gravityModel])
    (by linarith [Real.pi_gt_three]) (by norm_num [gravityModel])
    (by change 0 ≤ 4/Real.pi^2; positivity) hn hz hgap

theorem capillary_localizationSymbols_analytic {z : ℂ} (hz : |z.im| ≤ (1/4 : ℝ)) :
    AnalyticAt ℂ (zerothStripSymbol capillaryModel) z ∧
    AnalyticAt ℂ (firstStripSymbol capillaryModel) z ∧ AnalyticAt ℂ (secondStripSymbol capillaryModel) z := by
  apply localizationSymbols_analytic capillaryModel (by norm_num [capillaryModel])
    (by linarith [Real.pi_gt_three]) (by norm_num [capillaryModel])
    (by norm_num [capillaryModel]) (by norm_num [capillaryModel]) hz
  change dispersionRoot 3 z ≠ ((4/5 : ℝ) : ℂ)
  have h := capillary_complex_gap hz
  intro he
  push_cast at he
  rw [he, sub_self, norm_zero] at h
  norm_num at h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
