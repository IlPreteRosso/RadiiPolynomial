import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WaveLocalization
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RevisedEndpoint

noncomputable section
open MeasureTheory Complex ContinuousLinearMap
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem evenAverage_norm_le (u : SpectralL2) : ‖evenAverage u‖ ≤ ‖u‖ := by
  change ‖(1/2:ℝ) • (u+reflectSpectral u)‖ ≤ ‖u‖
  have h : ‖reflectSpectral u‖ = ‖u‖ := Lp.norm_compMeasurePreserving u _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have hT := norm_add_le u (reflectSpectral u)
  linarith

theorem evenAverage_restrict (u : GraphState) : evenAverage u.1 = u := by
  apply Subtype.ext
  have h : reflectSpectral u.1 = u.1 := sub_eq_zero.1 u.2
  change (1/2:ℝ) • (u.1+reflectSpectral u.1) = u.1
  rw [h,← two_smul ℝ,smul_smul]
  norm_num

theorem realL2_norm_le (u : ComplexL2) : ‖realL2 u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable (realL2 u))
  filter_upwards [realL2_ae u] with x hx
  rw [hx,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

def realEvenProjection : ComplexL2 →L[ℝ] GraphState := evenAverage.comp realL2

theorem realEvenProjection_norm_le (u : ComplexL2) : ‖realEvenProjection u‖ ≤ ‖u‖ :=
  (evenAverage_norm_le _).trans (realL2_norm_le u)

theorem realEvenProjection_embed (u : GraphState) : realEvenProjection (embedL2 u.1)=u := by
  change evenAverage (realL2 (embedL2 u.1))=u
  rw [re_embedL2,evenAverage_restrict]

namespace WaveTerms
variable {m : GraphModel} {p : WaveData} {a s : ℝ} (P : WaveTerms m p a s)

/-- The bounded cell operator at actual sampled frequencies. It acts on
the physical even real coordinate used by the finite cosine inverse. -/
def cellActionReal : GraphState →L[ℝ] GraphState :=
  realEvenProjection.comp ((P.cellSum.restrictScalars ℝ).comp
    (embedL2.comp evenSpectralSubmodule.subtypeL))

theorem graph_term_difference_le (center : GraphState) (hC : graphRealize m center=p.center)
    {D : ℝ} (hD : 0 ≤ D) (h : ‖P.lineSum-P.cellSum‖ ≤ D) :
    ‖physicalNonlinear s (graphProductCLM m P.symbol_gap P.lift_lower) center-P.cellActionReal‖ ≤ D := by
  apply opNorm_le_bound _ hD
  intro u
  let Q := physicalNonlinear s (graphProductCLM m P.symbol_gap P.lift_lower) center
  let U := embedL2 u.1
  change ‖Q u - realEvenProjection (P.cellSum U)‖ ≤ _
  have hL : Q u = realEvenProjection (P.lineSum U) := by
    rw [← P.lineSum_graph_readback center hC u,realEvenProjection_embed]
  rw [hL,← map_sub]
  exact (realEvenProjection_norm_le _).trans (((P.lineSum-P.cellSum).le_opNorm U).trans
    (by rw [norm_embedL2]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)))

theorem lineSum_cellSum_norm_le (D : CenterTerm → ℝ)
    (h : ∀ k, ‖P.lineTerm k-P.cellTerm k‖≤D k) :
    ‖P.lineSum-P.cellSum‖ ≤ D .zero+D .first+D .second := by
  let A := fun k => P.lineTerm k-P.cellTerm k
  have he : P.lineSum-P.cellSum=A .zero+A .first+A .second := by
    unfold lineSum cellSum A
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h .zero) (h .first))) (h .second))

end WaveTerms

private theorem gravity_exp_height : Real.exp (-(1/2:ℝ)*gravity.halfWidth) ≤ 1/1000 := by
  rw [show -(1/2:ℝ)*(gravity.halfWidth:ℝ) = -25 by change -(1/2:ℝ)*50 = _; norm_num]
  have h₁ := Real.add_one_le_exp (5:ℝ)
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (6:ℝ) by norm_num) (show (6:ℝ)≤Real.exp 5 by linarith) 5
  rw [← Real.exp_natCast_mul] at h₂
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  norm_num at h₂ ⊢
  linarith

private theorem capillary_exp_height : Real.exp (-(1/4:ℝ)*capillary.halfWidth) ≤ 1/1000 := by
  rw [show -(1/4:ℝ)*(capillary.halfWidth:ℝ) = -(1/2:ℝ)*(gravity.halfWidth:ℝ) by
    change -(1/4:ℝ)*100 = -(1/2:ℝ)*50; norm_num]
  exact gravity_exp_height

private theorem gravity_complex_error :
    ‖gravityTerms.lineSum-gravityTerms.cellSum‖ ≤ 3/1000 := by
  let D := fun k => gravitySmoothedError k+2*(gravityDerivativeSup k:ℝ)*(if k=.zero then 0 else 1/800)
  have h (k : CenterTerm) : ‖gravityTerms.lineTerm k-gravityTerms.cellTerm k‖ ≤ D k :=
    gravityTerms.lineTerm_cellTerm_norm_le k gravity_exp_height
      (by cases k <;> norm_num [gravitySmoothedError]) (gravity_smoothed_error_sq k)
  exact (gravityTerms.lineSum_cellSum_norm_le D h).trans
    (by norm_num [D,gravitySmoothedError,gravityDerivativeSup])

private theorem capillary_complex_error :
    ‖capillaryTerms.lineSum-capillaryTerms.cellSum‖ ≤ 9/1000 := by
  let D := fun k => capillarySmoothedError k+2*(capillaryDerivativeSup k:ℝ)*(if k=.zero then 0 else 1/800)
  have h (k : CenterTerm) : ‖capillaryTerms.lineTerm k-capillaryTerms.cellTerm k‖ ≤ D k :=
    capillaryTerms.lineTerm_cellTerm_norm_le k capillary_exp_height
      (by cases k <;> norm_num [capillarySmoothedError]) (capillary_smoothed_error_sq k)
  exact (capillaryTerms.lineSum_cellSum_norm_le D h).trans
    (by norm_num [D,capillarySmoothedError,capillaryDerivativeSup])

theorem gravity_real_localization :
    ‖physicalNonlinear (-1) gravity_product gravityGraphCenter-gravityTerms.cellActionReal‖ ≤ 3/1000 :=
  gravityTerms.graph_term_difference_le gravityGraphCenter gravityGraphCenter_realize (by norm_num) gravity_complex_error

theorem capillary_real_localization :
    ‖physicalNonlinear 1 capillary_product capillaryGraphCenter-capillaryTerms.cellActionReal‖ ≤ 9/1000 :=
  capillaryTerms.graph_term_difference_le capillaryGraphCenter capillaryGraphCenter_realize (by norm_num) capillary_complex_error

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
