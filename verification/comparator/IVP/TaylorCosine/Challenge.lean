import Paper

open RadiiPolynomial Set

namespace TaylorCosine

/-- A bounded linear map cannot re-expand every weight-one Taylor input at weight two. -/
theorem original_weight_fails :
    ¬ ∃ F : l1Weighted one →L[ℝ] l1Chebyshev two,
      ∀ a t, |t| ≤ 1 → (F a).eval t = a.eval t := by
  sorry

/-- The interior datum fixes a unique one-sided stored solution among all weight-two
competitors. Its series and its values on the closed interval have error at most 1/10. -/
theorem enclosure :
    ∃ b : State, Rows b ∧
      (∀ c, Rows c → c = b) ∧
      ‖b 0 - centre‖ ≤ 1 / 10 ∧
      AnalyticOnNhd ℝ (path b) (Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, |path b t 0 - centre.eval t| ≤ 1 / 10) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (path b) (fun _i : Fin 1 => path b t 0 * path b t 0 - path b t 0) t := by
  sorry

end TaylorCosine
