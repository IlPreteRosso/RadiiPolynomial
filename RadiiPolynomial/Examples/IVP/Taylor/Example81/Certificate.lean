import RadiiPolynomial.Examples.IVP.Taylor.Example81.Algebra
import RadiiPolynomial.Certification.IVP.Taylor

/-! The exact rational checks validate the Taylor root and its raw rows. -/

open scoped BigOperators Topology
open RadiiPolynomial IVP RadiiPolynomial.Certification.Rational

namespace Example81.Cert

/-- Exact weighted column-sup value, attained at column 9. -/
def Z₁_exact_bound : ℚ := 482763031 / 9859449600

private def budget : TaylorCertQ := ⟨Y₀_bound, Z₀_bound, Z₁_exact_bound, Z₂_bound, r_minus⟩

private theorem y0_check : numerics.ChecksY₀ f_cpoly x₀_q budget.Y₀ := by native_decide

private theorem z0_check : numerics.ChecksZ₀ExactCols (10 ^ 60) budget.Z₀ := by decide +kernel

private theorem z1_check : numerics.ChecksZ₁ker f_cpoly budget.Z₁ := by decide +kernel

private theorem z2_check : numerics.ChecksZ₂ f_cpoly budget.r₀ budget.Z₂ := by decide +kernel

private theorem r_pos : (0 : ℚ) < budget.r₀ := by decide +kernel

private theorem radius_check :
    budget.Z₂ * budget.r₀ ^ 2 - (1 - budget.Z₀ - budget.Z₁) * budget.r₀ + budget.Y₀ < 0 := by
  decide +kernel

private theorem head_agrees : numerics.TaylorJacobianAgrees f_cpoly :=
  HeadData.forTaylor_agrees _ _ _ _ _ _

/-- The computed residual estimate on the chosen state and centre. -/
theorem Y₀_le :
    Y₀_norm (data.G f x₀) data.abar
      (ContinuousLinearMap.id ℝ (XL1 ν_val L)) ≤ (Y₀_bound : ℝ) :=
  numerics.Y₀_sound ν_val_eq_q f_cpoly x₀ x₀_q (fun _ => rfl) y0_check

theorem Z₀_finBlockNorm_le :
    finiteBlockMatrixNorm ν_val data.defect.finBlock ≤ (Z₀_bound : ℝ) :=
  numerics.defectBy_sound ν_val_eq_q (taylorTail N) .exactCols (10 ^ 60) z0_check

theorem Z₁_le_exact :
    Z₁_norm (data.G f x₀) data.abar (ContinuousLinearMap.id ℝ (XL1 ν_val L))
      (data.composedApprox.toCLM (ν := ν_val)) ≤ (Z₁_exact_bound : ℝ) :=
  numerics.Z₁ker_sound ν_val_eq_q f_cpoly x₀ head_agrees z1_check

theorem Z₂_le_cert (c : XL1 ν_val L) (hc : c ∈ Metric.closedBall data.abar (r_minus : ℝ)) :
    Z₂_norm (data.G f x₀) data.abar (ContinuousLinearMap.id ℝ (XL1 ν_val L)) c ≤
      (Z₂_bound : ℝ) * (r_minus : ℝ) :=
  numerics.Z₂_sound ν_val_eq_q f_cpoly x₀ r_pos.le z2_check c hc

theorem radii_neg_exact :
    generalRadiiPolynomial (Y₀_bound : ℝ) (Z₀_bound : ℝ) (Z₁_exact_bound : ℝ)
      (fun _ => (Z₂_bound : ℝ)) (r_minus : ℝ) < 0 :=
  generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ radius_check

private theorem validated :
    (∃! a ∈ Metric.closedBall data.abar (r_minus : ℝ), data.G f x₀ a = 0) ∧
    ∀ a, data.G f x₀ a = 0 ↔ ∀ l n, ivpCoeffs f x₀ a l n = 0 :=
  budget.certify numerics ν_val_eq_q f_cpoly x₀_q .exactCols (10 ^ 60) head_agrees
    ⟨y0_check, z0_check, z1_check, z2_check, r_pos, radius_check⟩

/-- The validated returned map has a unique zero in the coefficient ball. -/
theorem main_theorem :
    ∃! a ∈ Metric.closedBall data.abar (r_minus : ℝ), data.G f x₀ a = 0 :=
  validated.1

/-- The finite defect and reciprocal tail detect the original raw equation. -/
theorem returned_zero_iff_rows (a : XL1 ν_val L) :
    data.G f x₀ a = 0 ↔ ∀ l n, ivpCoeffs f x₀ a l n = 0 :=
  validated.2 a

/-- The same ball contains exactly one raw zero. -/
theorem ivp_main_theorem :
    ∃! a ∈ Metric.closedBall data.abar (r_minus : ℝ), ∀ l n, ivpCoeffs f x₀ a l n = 0 :=
  (existsUnique_congr fun a => and_congr_right fun _ => returned_zero_iff_rows a).mp main_theorem

end Example81.Cert
