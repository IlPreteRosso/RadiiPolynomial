import Paper
import RadiiPolynomial.Examples.IVP.Taylor.Example81.Cosine

open RadiiPolynomial Set

namespace TaylorCosine

/-- A bounded linear map cannot re-expand every weight-one Taylor input at weight two. -/
theorem original_weight_fails :
    ¬ ∃ F : l1Weighted one →L[ℝ] l1Chebyshev two,
      ∀ a t, |t| ≤ 1 → (F a).eval t = a.eval t :=
  Example81.Cosine.original_weight_fails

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
  obtain ⟨b, hb, hu, he, ha, hp⟩ := Example81.Cosine.enclosure
  have hd := (ChebyshevIVP.isSolutionAtZero_iff.mp hb).2.2
  have hv : Example81.x₀ = fun _ : Fin 1 => (1 : ℝ) / 2 := by
    funext i
    norm_num [Example81.x₀, Example81.x₀_q]
  rw [hv] at hb hu
  have rows (y : State) : Rows y ↔
      ChebyshevIVP.IsSolutionAtZero Example81.f_cpoly (fun _ => 1 / 2) y := by
    unfold Rows ChebyshevIVP.IsSolutionAtZero
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    rw [Subsingleton.elim i 0]
    rfl
  exact ⟨b, (rows b).mpr hb, fun c hc => hu c ((rows c).mp hc), he, ha, hp, hd⟩

end TaylorCosine
