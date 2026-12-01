import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapOperator
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ErrorArithmetic

/-! Changes of frequency and finite coefficient inputs in the actual
preconditioned Cahn–Hilliard equation. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
set_option maxRecDepth 2048
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private def squaredHeadSymbol (j : Grid) : ℂ :=
  if j.1.natAbs ≤ 20 then -((j.1 : ℝ)^2 : ℂ) else 0

private theorem squaredHeadSymbol_bound (j : Grid) : ‖squaredHeadSymbol j‖ ≤ 400 := by
  unfold squaredHeadSymbol
  split_ifs with h
  · have hz : |j.1| ≤ (20 : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
    have hr : |(j.1 : ℝ)| ≤ 20 := by exact_mod_cast hz
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans (by norm_num : (20:ℝ)^2 ≤ 400)
  · simp

private def spatialHead : Family →L[ℂ] Family :=
  diagCLM squaredHeadSymbol 400 squaredHeadSymbol_bound

private theorem spatialHead_bound : ‖spatialHead‖ ≤ 400 :=
  norm_diagCLM_le _ _ _ (by norm_num)

def boundedLaplacian (pSq : ℝ) : Family →L[ℂ] Family := (pSq : ℂ) • spatialHead

theorem boundedLaplacian_coeff (p : ℝ) (u : Family) (n : Grid) :
    toRealSeq (boundedLaplacian p u) n =
      (p : ℂ) * (if n.1.natAbs ≤ 20 then -((n.1:ℝ)^2 : ℂ) else 0) * toRealSeq u n := by
  rw [boundedLaplacian, smul_apply, toRealSeq_smul, Pi.smul_apply,
    spatialHead, toRealSeq_diagCLM, squaredHeadSymbol, smul_eq_mul, mul_assoc]

theorem boundedLaplacian_norm (pSq : ℝ) (h : |pSq| ≤ 16) :
    ‖boundedLaplacian pSq‖ ≤ 6400 := by
  rw [boundedLaplacian, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have ht := mul_le_mul h spatialHead_bound (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 16)
  exact ht.trans (by norm_num)

theorem boundedLaplacian_comp_error :
    ‖boundedLaplacian (Real.pi^2) - boundedLaplacian piSquareQ‖ ≤ 4/10^10 := by
  have he : boundedLaplacian (Real.pi^2) - boundedLaplacian piSquareQ =
      (((Real.pi^2-piSquareQ : ℝ) : ℂ)) • spatialHead := by
    simpa only [boundedLaplacian, Complex.ofReal_sub] using
      (sub_smul ((Real.pi^2 : ℝ) : ℂ) (piSquareQ : ℂ) spatialHead).symm
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have ht := mul_le_mul realPiSquare_error spatialHead_bound (norm_nonneg _) (by norm_num)
  exact ht.trans (by norm_num)

def cubicPart (u : Family) : Family := chartBeta * (u-u^3-chartC)

private theorem gen2_norm : ‖gen₂‖ ≤ 1 := by
  rw [gen₂, norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num [norm_div]]
  have h := norm_add_le (familyAtom (0,0,1)) (familyAtom (0,0,-1))
  rw [norm_familyAtom, norm_familyAtom] at h
  linarith

private theorem chartC_norm : ‖chartC‖ ≤ 1/10 := by
  rw [chartC, norm_smul, show ‖(1/10 : ℂ)‖ = 1/10 by norm_num [norm_div]]
  linarith [gen2_norm]

theorem cubicPart_snap_difference (hBeta : ‖chartBeta‖ ≤ 44) :
    ‖cubicPart approximation - cubicPart snapApproximation‖ ≤
      64*‖approximation-snapApproximation‖ := by
  let u := approximation
  let v := snapApproximation
  have h₀ : ‖u‖ ≤ 0.382 := approximation_norm_bound.trans (by norm_num : (381:ℝ)/1000 ≤ 0.382)
  have h₁ : ‖v‖ ≤ 0.382 := snap_norm
  have hEq : cubicPart u - cubicPart v =
      chartBeta * ((u-v) * (1 - (u^2 + u*v + v^2))) := by
    simp only [cubicPart]
    ring
  have h₂ : ‖u^2 + u*v + v^2‖ ≤ 3*(0.382:ℝ)^2 := by
    have hu₂ := (norm_pow_le u 2).trans (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
    have hv₂ := (norm_pow_le v 2).trans (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    have huv := (norm_mul_le u v).trans
      (mul_le_mul h₀ h₁ (norm_nonneg _) (by norm_num))
    linarith [norm_add_le (u^2+u*v) (v^2), norm_add_le (u^2) (u*v)]
  have h₃ : ‖1-(u^2+u*v+v^2)‖ ≤ 1+3*(0.382:ℝ)^2 := by
    have h := norm_sub_le (1 : Family) (u^2+u*v+v^2)
    rw [norm_one] at h
    linarith
  rw [hEq]
  calc
    _ ≤ ‖chartBeta‖ * ‖(u-v) * (1-(u^2+u*v+v^2))‖ := norm_mul_le _ _
    _ ≤ ‖chartBeta‖ * (‖u-v‖ * ‖1-(u^2+u*v+v^2)‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ 44 * (‖u-v‖ * (1+3*(0.382:ℝ)^2)) := by
      apply mul_le_mul hBeta (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
      · positivity
      · norm_num
    _ ≤ 64*‖u-v‖ := by
      have ht := mul_le_mul_of_nonneg_right
        (show 44*(1+3*(0.382:ℝ)^2) ≤ 64 by norm_num) (norm_nonneg (u-v))
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

theorem boundedLaplacian_snap_raw (hBeta : ‖chartBeta‖ ≤ 44) :
    ‖boundedLaplacian piSquareQ snapApproximation + cubicPart snapApproximation‖ ≤ 2500 := by
  let v := snapApproximation
  have h₁ : ‖v‖ ≤ 0.382 := snap_norm
  have hD := boundedLaplacian_norm piSquareQ
    (by rw [abs_of_nonneg (zero_le_one.trans piSquareQ_ge_one)]; exact piSquareQ_lt_sixteen.le)
  have hu := (ContinuousLinearMap.le_opNorm (boundedLaplacian piSquareQ) v).trans
    (mul_le_mul hD h₁ (norm_nonneg _) (by norm_num))
  have hv3 := (norm_pow_le v 3).trans (pow_le_pow_left₀ (norm_nonneg _) h₁ 3)
  have hpoly : ‖v-v^3-chartC‖ ≤ (0.382:ℝ)+(0.382:ℝ)^3+1/10 := by
    linarith [norm_sub_le (v-v^3) chartC, norm_sub_le v (v^3), chartC_norm]
  have hn := (norm_mul_le chartBeta (v-v^3-chartC)).trans
    (mul_le_mul hBeta hpoly (norm_nonneg _) (by norm_num))
  change ‖boundedLaplacian piSquareQ v + (chartBeta*(v-v^3-chartC))‖ ≤ _
  linarith [norm_add_le (boundedLaplacian piSquareQ v) (chartBeta*(v-v^3-chartC))]

private theorem actualLap_atom (n : Grid) (hn : n.1.natAbs ≤ 20) :
    boundedLaplacian (Real.pi^2) (familyAtom n) = lap n.1 • familyAtom n := by
  rw [boundedLaplacian, smul_apply, spatialHead, diagCLM_single, squaredHeadSymbol,
    ite_eq_left hn, mul_one, single_smul, smul_smul]
  congr 1
  simp only [lap, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
  ring

theorem preconditionedG_at_actual_center :
    preconditionedG approximation =
      regeneratedInverse (boundedLaplacian (Real.pi^2) approximation + cubicPart approximation) := by
  rw [preconditionedG, cubicPart, map_add]
  congr 1
  change preconditionedLinear approximation =
    (regeneratedInverse.comp (boundedLaplacian (Real.pi^2))) approximation
  rw [← (hasSum_single_mapCLM preconditionedLinear approximation).tsum_eq,
    ← (hasSum_single_mapCLM (regeneratedInverse.comp (boundedLaplacian (Real.pi^2))) approximation).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : n.1.natAbs ≤ 20
  · rw [single_smul, map_smul, map_smul, preconditionedLinear_head n hn,
      ContinuousLinearMap.comp_apply, actualLap_atom n hn, map_smul]
  · rw [center_band n (lt_of_not_ge hn), single_smul, zero_smul, map_zero, map_zero]

/-- The remaining reference premise is the identification of the checked
snapped head and tail witness with their actual coefficient-space map. -/
theorem actual_displacement_of_reference (hBeta : ‖chartBeta‖ ≤ 44)
    (href : ‖snappedInverse (boundedLaplacian piSquareQ snapApproximation + cubicPart snapApproximation)‖ ≤ 0.000011105) : ‖preconditionedG approximation‖ ≤ 0.0000112 := by
  rw [preconditionedG_at_actual_center]
  apply residual_transfer
  · apply boundedLaplacian_norm
    rw [abs_of_nonneg (sq_nonneg _)]
    have ht := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
    norm_num at ht
    exact ht
  · exact boundedLaplacian_comp_error
  · exact regeneratedInverse_norm.trans (by norm_num : (4659:ℝ)/200 ≤ 23.295)
  · exact snappedInverse_error
  · exact cubicPart_snap_difference hBeta
  · exact boundedLaplacian_snap_raw hBeta
  · exact href

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
