import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SeriesPreconditioner
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HighDiagonal
noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open scoped ENNReal
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

def lowCut (N : ℕ) : SeriesL2 →L[ℂ] SeriesL2 := ContinuousLinearMap.id ℂ _-highCut N
@[simp] theorem lowCut_coeff (N : ℕ) (x : SeriesL2) (i : ℤ) :
    lowCut N x i = if i.natAbs≤N then x i else 0 := by
  change x i - highCut N x i=_
  rw [highCut_coeff];by_cases h:i.natAbs≤N <;> simp [h,show (N < i.natAbs) ↔ ¬ i.natAbs≤N by omega]

theorem highCut_high (N : ℕ) (x : SeriesL2) : High N (highCut N x) := by
  intro j h;simp [highCut_coeff,not_lt.mpr h]

theorem norm_sq_series (x : SeriesL2) : ‖x‖^2=∑' i : ℤ, ‖x i‖^2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [←Real.sqrt_eq_rpow,Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)]

theorem summable_sq (x : SeriesL2) : Summable (fun i : ℤ => ‖x i‖^2) := by
  simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)

theorem cut_sq (N : ℕ) (x : SeriesL2) :
    ‖x‖^2=‖lowCut N x‖^2+‖highCut N x‖^2 := by
  rw [norm_sq_series,norm_sq_series,norm_sq_series,←(summable_sq (lowCut N x)).tsum_add (summable_sq (highCut N x))]
  apply tsum_congr;intro i
  by_cases h:i.natAbs≤N <;> simp [h,show (N < i.natAbs) ↔ ¬ i.natAbs≤N by omega]

theorem highCut_le (N : ℕ) (x : SeriesL2) : ‖highCut N x‖≤‖x‖ := by
  have h:=cut_sq N x
  nlinarith [norm_nonneg x,norm_nonneg (highCut N x),sq_nonneg ‖lowCut N x‖]

theorem highCut_defect {N : ℕ} (B : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ)
    (x z : SeriesL2) :
    highCut N (x-seriesB B W z) = highCut N (x-multSeries (Finset.Icc (-(N:ℤ)) N) (signedWeight W) z) := by
  ext i
  by_cases h:N < i.natAbs <;>
    simp only [highCut_coeff,h,ite_true,ite_false,FunLike.coe_sub,Pi.sub_apply,seriesB_coeff]
  simp only [dite_eq_right (not_le_of_gt h),multSeries_coeff]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
