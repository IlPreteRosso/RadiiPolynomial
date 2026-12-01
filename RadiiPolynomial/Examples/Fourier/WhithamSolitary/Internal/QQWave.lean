import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ArchivedWeight
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualOps
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.QQCase
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CutNorm
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem high_caps (w : WaveCase) (j : ℤ) (hj : w.data.order<j.natAbs) :
    |1/cellEll (caseModel w) w.data j+betaFor w| ≤ circleCap w ∧
      |1/cellEll (caseModel w) w.data j| ≤ invCap w := by
  rw [ell_abs]
  cases w
  · change 800<j.natAbs at hj
    have h:=sampled_gravity hj
    have hb : betaFor .gravityCase=1/(11/10) := by norm_num [betaFor,bNumerator,bDenominator]
    have hc : (circleCap .gravityCase:ℝ)=(70/67)*(1/7)/(11/10) := by norm_num [circleCap]
    have hv : (invCap .gravityCase:ℝ)=70/67 := by norm_num [invCap]
    rw [hb,hc,hv]
    exact ⟨h.2,h.1⟩
  · change 500<j.natAbs at hj
    have h:=sampled_capillary hj
    have hb : betaFor .capillaryCase=0 := by norm_num [betaFor,bNumerator,bDenominator]
    have hc : (circleCap .capillaryCase:ℝ)=5/29 := by norm_num [circleCap]
    have hv : (invCap .capillaryCase:ℝ)=5/29 := by norm_num [invCap]
    rw [hb,add_zero,hc,hv]
    exact ⟨h,h⟩

theorem checked_QQ (w : WaveCase) (x : SeriesL2) (hx : High w.data.order x) :
    ‖highCut w.data.order (waveDefect w x)‖≤(qqCap w:ℝ)*‖x‖ := by
  let N:=w.data.order
  have eq : highCut N (waveDefect w x)=highCut N (x-represent (archiveW w) (D w x)) := by
    rw [waveDefect,B,sub_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,highCut_defect]
    change highCut N (x-multSeries (band w.data) _ (D w x))=_
    rw [archivedWeight_representation]
    rfl
  rw [eq]
  apply (highCut_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (qq_budget_actual w) (norm_nonneg _))
  unfold D cellDerivative archiveW
  apply high_block_bound
  · cases w <;> norm_num [circleCap]
  · cases w <;> norm_num [invCap]
  · intro j hj;exact (high_caps w j hj).1
  · intro j hj;exact (high_caps w j hj).2
  · exact hx

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
