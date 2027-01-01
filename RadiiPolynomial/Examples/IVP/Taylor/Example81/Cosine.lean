import RadiiPolynomial.Applications.IVP.Chebyshev.FromTaylor
import RadiiPolynomial.Applications.IVP.Chebyshev.Analyticity
import RadiiPolynomial.Examples.IVP.Taylor.Example81.CosineData

/-!
# Example 8.1 at the weight needed for a cosine enclosure

The given weight-one Taylor enclosure alone does not justify a bounded conversion
to cosine weight two. The same eleven Taylor coefficients and generated head
pass the radii test at weight 5/4 with new budgets. Re-expanding then gives
an explicit stored cosine centre with the same error radius 1/10.

This is still the logistic equation with value 1/2 at **zero**. Example 14.2.1
prescribes that value at −1. No cosine return matrix or closed form is used.
-/

noncomputable section
open RadiiPolynomial ChebyshevIVP IVP Set Polynomial.Chebyshev

namespace Example81.Cosine

/-- Each positive mode k costs 2^k times its stored magnitude. -/
def weight : PosReal := ⟨2, by norm_num⟩

instance : Fact (1 ≤ (weight : ℝ)) := ⟨by change (1 : ℝ) ≤ 2; norm_num⟩

/-- At the original Taylor weight no bounded linear change reads every series. -/
theorem original_weight_fails :
    ¬ ∃ F : l1Weighted ν_val →L[ℝ] l1Chebyshev weight,
      ∀ a t, |t| ≤ 1 → (F a).eval t = a.eval t := by
  rw [l1Weighted.exists_toChebyshev_iff]
  change ¬ ((2 : ℝ) + 2⁻¹) / 2 ≤ 1
  norm_num

private def s : PosReal := ⟨5/4, by norm_num⟩

private theorem admissible : ((weight : ℝ) + (weight : ℝ)⁻¹) / 2 ≤ (s : ℝ) := by
  change ((2 : ℝ) + 2⁻¹) / 2 ≤ 5/4
  norm_num

private theorem coe_s : (s : ℝ) = (head.ν_q : ℝ) := by
  change (5 : ℝ) / 4 = ((5 / 4 : ℚ) : ℝ)
  norm_num

private def source := head.taylor s coe_s

private theorem checked :
    ∃ a ∈ Metric.closedBall source.abar (r_minus : ℝ),
      ∀ i n, ivpCoeffs (IVP.banachField f_cpoly) x₀ a i n = 0 := by
  have same : head.TaylorJacobianAgrees f_cpoly := HeadData.forTaylor_agrees N f_cpoly
    numerics.A_col numerics.abar_Q (5/4) numerics.habar_size
  have h : budget.Checks head f_cpoly x₀_q .exactCols (10 ^ 60) :=
    ⟨residual, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  obtain ⟨unique, rows⟩ := budget.certify head coe_s f_cpoly x₀_q .exactCols (10 ^ 60) same h
  obtain ⟨a, ha, hzero⟩ := unique.exists
  exact ⟨a, ha, (rows a).mp hzero⟩

/-- Stored one-sided coefficients. Every omitted mode vanishes. -/
def centre : l1Chebyshev weight :=
  l1Chebyshev.single 0 (1/2) +
  l1Chebyshev.single 1 (-231577/1966080) +
  l1Chebyshev.single 3 (4087/1769472) +
  l1Chebyshev.single 5 (-379/6881280) +
  l1Chebyshev.single 7 (1/786432) +
  l1Chebyshev.single 9 (-31/743178240)

private lemma centre_read (t : ℝ) : centre.eval t = (source.abar 0).eval t := by
  change centre.eval t = (l1Weighted.ofRatArray (ν := s) abar_0).eval t
  rw [l1Chebyshev.eval, l1Weighted.eval_ofRatArray, tsum_eq_sum (s := Finset.range 9)]
  · let u := fun n : ℕ => (T ℝ (n:ℤ)).eval t
    have hu (n : ℕ) : u n.succ.succ = 2*t*u n.succ - u n := by
      simp only [u, show (↑n.succ.succ : ℤ) = (n:ℤ)+2 by omega,
        show (↑n.succ : ℤ) = (n:ℤ)+1 by omega, T_add_two,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have h0 : u 0 = 1 := by simp [u]
    have h1 : u 1 = t := by simp [u]
    rw [show abar_0.size = 11 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [centre, l1Chebyshev.toSeq_add, l1Chebyshev.toSeq_single]
    norm_num [abar_0, Array.getD_eq_getD_getElem?]
    rw [show (T ℝ 3).eval t = u 3 from rfl, show (T ℝ 5).eval t = u 5 from rfl,
      show (T ℝ 7).eval t = u 7 from rfl, show (T ℝ 9).eval t = u 9 from rfl,
      hu 7, hu 6, hu 5, hu 4, hu 3, hu 2, hu 1, hu 0, h0, h1]
    ring
  · intro n hn
    rw [Finset.mem_range] at hn
    simp [centre, l1Chebyshev.toSeq_single, show ∀ j : ℤ, j ≤ 9 → (n:ℤ)+1 ≠ j by
      intros; omega]

private theorem converted_centre : l1Weighted.toChebyshev admissible (source.abar 0) = centre := by
  apply l1Chebyshev.eq_of_eval_eq (l1Weighted.toChebyshev_negSucc admissible _) _
    (fun t ht => (l1Weighted.eval_toChebyshev admissible _ t (abs_le.mpr ht)).trans
      (centre_read t).symm)
  intro n
  simp [centre, l1Chebyshev.toSeq_single]

/-- A second enclosure for the IVP already certified at Taylor weight one.
The radius 1/10 is retained for comparison in stored coefficient norm. No later
estimate depends on its sharpness. Every stored solution with the given interior
value agrees, without a ball condition on the competitor. -/
theorem enclosure :
    ∃ b : XCheb weight L, IsSolutionAtZero f_cpoly x₀ b ∧
      (∀ c, IsSolutionAtZero f_cpoly x₀ c → c = b) ∧
      ‖b 0 - centre‖ ≤ 1 / 10 ∧
      AnalyticOnNhd ℝ (x_sol b) (Icc (-1 : ℝ) 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, |x_sol b t 0 - centre.eval t| ≤ 1 / 10 := by
  obtain ⟨a, ha, hr⟩ := checked
  obtain ⟨b, hb, hu, he, _⟩ := transfer_enclosure admissible hr ha
  rw [Metric.mem_closedBall, dist_eq_norm, show (r_minus : ℝ) = 1 / 10 by norm_num [r_minus]] at he
  have h : ‖b 0 - centre‖ ≤ 1 / 10 := by
    rw [← converted_centre]
    exact (norm_le_pi_norm (b - l1Weighted.toChebyshev admissible ∘ source.abar) 0).trans he
  have hw : 2 ≤ (weight : ℝ) := le_rfl
  refine ⟨b, hb, hu, h, analyticOnNhd_x_sol (one_lt_two.trans_le hw) b, fun t ht => ?_⟩
  let E : l1Chebyshev weight →L[ℝ] ℝ := l1Chebyshev.evalAtCLM t (abs_le.mpr ht)
  change |E (b 0) - E centre| ≤ _
  rw [← map_sub]
  exact (l1Chebyshev.abs_eval_le_norm_of_two_le hw _ (abs_le.mpr ht)).trans h

end Example81.Cosine
end
