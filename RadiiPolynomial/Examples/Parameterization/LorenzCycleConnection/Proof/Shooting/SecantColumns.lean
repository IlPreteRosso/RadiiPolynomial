import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingData

/-! A bounded secant error can be carried by a column at a
largest initial difference coordinate. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Finset

theorem correction_of_secant_error (δ e : Spatial) (C : ℝ) (hC : 0≤C)
    (h : ‖e‖≤C*‖δ‖) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.mulVec δ=e ∧ ∀ i j, |B i j|≤C := by
  by_cases hz : δ=0
  · have he : e=0 := norm_eq_zero.mp (le_antisymm
        (by simpa only [hz,norm_zero,mul_zero] using h) (norm_nonneg _))
    exact ⟨0,by simp [he],by simp [hC]⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image univ (fun i : Fin 3 => |δ i|) univ_nonempty
  have hn : ‖δ‖ = |δ j| := by
    refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg (δ j))).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact hj' _ (mem_univ i)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm δ j
  have hJ : δ j≠0 := by
    intro he
    apply hz
    apply norm_eq_zero.mp
    rw [hn,he,abs_zero]
  let B : Matrix (Fin 3) (Fin 3) ℝ := fun i k => if k=j then e i/δ j else 0
  refine ⟨B,?_ ,?_⟩
  · funext i
    rw [Matrix.mulVec,dotProduct]
    change (∑ k : Fin 3, (if k=j then e i/δ j else 0)*δ k)=e i
    simp only [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq',ite_eq_left (mem_univ _),div_mul_cancel₀ _ hJ]
  · intro i k
    by_cases hk : k=j
    · rw [show B i k=e i/δ j by simp [B,hk],abs_div,
        div_le_iff₀ (abs_pos.mpr hJ),←hn]
      exact (Real.norm_eq_abs (e i) ▸ norm_le_pi_norm e i).trans h
    · simp [B,hk,hC]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
