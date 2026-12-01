import RadiiPolynomial.Examples.Marchal.Proof.Geometry.PolynomialNodes
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Residual Polynomial Polynomial.Chebyshev
noncomputable section
set_option maxRecDepth 2048
theorem witness_upper (w:Fin 139→ℤ) (S:ℕ) (bound:witnessBudget w S)
    (s:ℝ) (hs:|s|≤1) : (witnessFrom w).eval s≤-((S:ℝ)^2)/5 := by
  unfold witnessBudget at bound
  have hb : 5*((w 0:ℝ)+∑ i:Fin 138,|(w i.succ:ℝ)|)≤ -(S:ℝ)^2 := by exact_mod_cast bound
  rw [witnessFrom,eval_finsetSum,Fin.sum_univ_succ]
  simp only [eval_mul,eval_C,Fin.val_zero,Nat.cast_zero,T_zero,mul_one]
  calc
    _ ≤ (w 0:ℝ)+∑ i:Fin 138, |(w i.succ:ℝ)| := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum;intro i _
      exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_T_real_le_one _ hs))
    _ ≤ _ := by linarith only [hb]


end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
