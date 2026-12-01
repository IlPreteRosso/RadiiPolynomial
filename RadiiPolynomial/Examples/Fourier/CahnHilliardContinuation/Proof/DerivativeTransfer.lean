import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FrequencyRounding
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Curvature

/-! The exact snapped derivative has the same identity tail as the decoded
preconditioned derivative. Its operator comparison to the decoded center
is bounded, with only a finite Laplacian head entering the difference. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def multiplier (u : Family) : Family := chartBeta * (1-3*u^2)

def snappedDG : Family →L[ℂ] Family :=
  preconditionedLinear - regeneratedInverse.comp (boundedLaplacian (Real.pi^2)) +
    snappedInverse.comp (boundedLaplacian piSquareQ) +
    snappedInverse.comp (mulLeftCLM (multiplier snapApproximation))

private theorem mulLeft_bound (q : Family) : ‖mulLeftCLM (𝕜 := ℂ) q‖ ≤ ‖q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    simpa only [mulLeftCLM_apply] using norm_mul_le q v

private theorem multiplier_norm_snap : ‖multiplier snapApproximation‖ ≤ 64 := by
  have hthree : ‖(3:Family)*snapApproximation^2‖ = 3*‖snapApproximation^2‖ := by
    rw [show (3:Family)*snapApproximation^2 = (3:ℂ)•snapApproximation^2 by
      simp only [Algebra.smul_def,map_ofNat], norm_smul]
    norm_num
  have hs := norm_sub_le (1:Family) ((3:Family)*snapApproximation^2)
  rw [norm_one,hthree] at hs
  have hpow := (norm_pow_le snapApproximation 2).trans
    (pow_le_pow_left₀ (norm_nonneg _) snap_norm 2)
  have hraw : ‖1 - (3:Family)*snapApproximation^2‖ ≤ 1+3*(0.382:ℝ)^2 := by linarith
  have h := (norm_mul_le chartBeta (1-3*snapApproximation^2)).trans
    (mul_le_mul beta_norm_bound hraw (norm_nonneg _) (by norm_num))
  exact h.trans (by norm_num)

set_option maxRecDepth 2048 in
private theorem multiplier_difference : ‖multiplier approximation - multiplier snapApproximation‖ ≤
    61/10^13 := by
  let u := approximation
  let v := snapApproximation
  have h : multiplier u-multiplier v = (-3:ℂ) • (chartBeta*((u-v)*(u+v))) := by
    simp only [multiplier, Algebra.smul_def, map_neg, map_ofNat]
    ring
  change ‖multiplier u-multiplier v‖ ≤ _
  rw [h,norm_smul,show ‖(-3:ℂ)‖=3 by norm_num]
  have hsum : ‖u+v‖ ≤ 0.763 :=
    (norm_add_le _ _).trans ((add_le_add approximation_norm_bound snap_norm).trans (by norm_num))
  have hsub : ‖u-v‖ ≤ 6/10^14 := snapApproximation_error
  have hprod := (norm_mul_le (u-v) (u+v)).trans
    (mul_le_mul hsub hsum (norm_nonneg _) (by positivity))
  have hb := (norm_mul_le chartBeta ((u-v)*(u+v))).trans
    (mul_le_mul beta_norm_bound hprod (norm_nonneg _) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by norm_num)

set_option maxRecDepth 2048 in
theorem derivativeSnap_error : ‖preconditionedDG approximation - snappedDG‖ ≤ 4/10^8 := by
  let D := boundedLaplacian (Real.pi^2)
  let Dq := boundedLaplacian piSquareQ
  let A := regeneratedInverse
  let Aq := snappedInverse
  let B := mulLeftCLM (𝕜 := ℂ) (multiplier approximation)
  let Bq := mulLeftCLM (𝕜 := ℂ) (multiplier snapApproximation)
  have he : preconditionedDG approximation-snappedDG =
    A.comp (D-Dq) + A.comp (B-Bq) + (A-Aq).comp Dq + (A-Aq).comp Bq := by
    ext v
    simp only [preconditionedDG, snappedDG, multiplier, D,Dq,A,Aq,B,Bq,
      sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hB : ‖B-Bq‖ ≤ 61/10^13 := by
    have he : B-Bq = mulLeftCLM (𝕜 := ℂ) (multiplier approximation - multiplier snapApproximation) := by
      ext v
      simp only [B,Bq,sub_apply,mulLeftCLM_apply,sub_mul]
    rw [he]
    exact (mulLeft_bound _).trans multiplier_difference
  have hA := regeneratedInverse_norm
  have h₁ := (ContinuousLinearMap.opNorm_comp_le A (D-Dq)).trans
    (mul_le_mul hA boundedLaplacian_comp_error (norm_nonneg _) (by norm_num))
  have h₂ := (ContinuousLinearMap.opNorm_comp_le A (B-Bq)).trans
    (mul_le_mul hA hB (norm_nonneg _) (by norm_num))
  have hq16 : |piSquareQ| ≤ 16 := by
    rw [abs_of_nonneg (zero_le_one.trans piSquareQ_ge_one)]
    exact piSquareQ_lt_sixteen.le
  have hDq : ‖Dq‖ ≤ 6400 := boundedLaplacian_norm _ hq16
  have hBq : ‖Bq‖ ≤ 64 := (mulLeft_bound _).trans multiplier_norm_snap
  have h₃ := (ContinuousLinearMap.opNorm_comp_le (A-Aq) Dq).trans
    (mul_le_mul snappedInverse_error hDq (norm_nonneg _) (by norm_num))
  have h₄ := (ContinuousLinearMap.opNorm_comp_le (A-Aq) Bq).trans
    (mul_le_mul snappedInverse_error hBq (norm_nonneg _) (by norm_num))
  rw [he]
  linarith [norm_add_le (A.comp (D-Dq)) (A.comp (B-Bq)),
    norm_add_le (A.comp (D-Dq) + A.comp (B-Bq)) ((A-Aq).comp Dq),
    norm_add_le (A.comp (D-Dq) + A.comp (B-Bq) + (A-Aq).comp Dq) ((A-Aq).comp Bq)]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
