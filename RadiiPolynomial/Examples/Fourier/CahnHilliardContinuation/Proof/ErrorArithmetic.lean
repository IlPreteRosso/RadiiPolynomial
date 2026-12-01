import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapBounds
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Curvature

/-! Error propagation from the snapped, rational-pi evaluation to the
original decoded displacement. The signed arithmetic certificate supplies
one reference displacement, with the analytic identities to be linked
to the three-index box realization. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation

theorem snap_norm : ‖snapApproximation‖ ≤ 0.382 := by
  have hx := norm_sub_le approximation (approximation - snapApproximation)
  rw [sub_sub_cancel] at hx
  linarith [approximation_norm_bound, snapApproximation_error]

set_option maxRecDepth 1024 in
theorem residual_transfer
    (D Dq A Aq : Family →L[ℂ] Family) (N : Family → Family)
    (hD : ‖D‖ ≤ 6400) (hDq : ‖D-Dq‖ ≤ 4/10^10)
    (hA : ‖A‖ ≤ 23.295) (hAq : ‖A-Aq‖ ≤ 107/10^14)
    (hN : ‖N approximation - N snapApproximation‖ ≤ 64*‖approximation-snapApproximation‖)
    (hFq : ‖Dq snapApproximation + N snapApproximation‖ ≤ 2500)
    (href : ‖Aq (Dq snapApproximation + N snapApproximation)‖ ≤ 0.000011105) :
    ‖A (D approximation + N approximation)‖ ≤ 0.0000112 := by
  let a := approximation
  let q := snapApproximation
  let F := D a + N a
  let Fq := Dq q + N q
  have hq : ‖q‖ ≤ 0.382 := snap_norm
  have ha : ‖a-q‖ ≤ 6/10^14 := snapApproximation_error
  have hE : F-Fq = D (a-q) + (D-Dq) q + (N a - N q) := by
    simp only [F, Fq, map_sub, sub_apply]
    abel
  have ferr : ‖F-Fq‖ ≤ 541/10^12 := by
    rw [hE]
    have he := norm_add_le (D (a-q) + (D-Dq) q) (N a - N q)
    have h₁ := norm_add_le (D (a-q)) ((D-Dq) q)
    have h₂ := (ContinuousLinearMap.le_opNorm D (a-q)).trans
      (mul_le_mul hD ha (norm_nonneg _) (by norm_num))
    have h₃ := (ContinuousLinearMap.le_opNorm (D-Dq) q).trans
      (mul_le_mul hDq hq (norm_nonneg _) (by norm_num))
    have h₄ := hN.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
    linarith
  have e : A F = Aq Fq + A (F-Fq) + (A-Aq) Fq := by
    simp only [map_sub, sub_apply]
    abel
  have u₁ := (ContinuousLinearMap.le_opNorm A (F-Fq)).trans
    (mul_le_mul hA ferr (norm_nonneg _) (by norm_num))
  have u₂ := (ContinuousLinearMap.le_opNorm (A-Aq) Fq).trans
    (mul_le_mul hAq hFq (norm_nonneg _) (by norm_num))
  change ‖A F‖ ≤ _
  rw [e]
  have h₁ := norm_add_le (Aq Fq + A (F-Fq)) ((A-Aq) Fq)
  have h₂ := norm_add_le (Aq Fq) (A (F-Fq))
  linarith [href]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
