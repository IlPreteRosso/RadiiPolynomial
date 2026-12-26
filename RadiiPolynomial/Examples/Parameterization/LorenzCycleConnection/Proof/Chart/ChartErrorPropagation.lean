import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartRecurrence

/-! The higher-order error check is a finite induction, with the
individual low Taylor errors retained until the tail cutoff. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial Finset
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

theorem stageQuad_delta (x y a b : Stage ν) :
    stageQuad ν x y-stageQuad ν a b =
      stageQuad ν (x-a) b+stageQuad ν a (y-b)+stageQuad ν (x-a) (y-b) := by
  apply (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin 3=>RadiiPolynomial.Parameterization.HomologicalInverse.Layer ν)).injective
  funext i
  change (stageQuad ν x y-stageQuad ν a b) i =
    (stageQuad ν (x-a) b+stageQuad ν a (y-b)+stageQuad ν (x-a) (y-b)) i
  simp only [PiLp.sub_apply,PiLp.add_apply]
  fin_cases i <;> simp [stageQuad,PiLp.sub_apply] <;> ring

theorem stageQuad_delta_bound (x y a b : Stage ν) :
    ‖stageQuad ν x y-stageQuad ν a b‖ ≤ ‖x-a‖*‖b‖+‖a‖*‖y-b‖+‖x-a‖*‖y-b‖ := by
  rw [stageQuad_delta ν]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (stageQuad_bound ν _ _) (stageQuad_bound ν _ _)))
    (stageQuad_bound ν _ _))

def costTerms (m e : ℕ→ℝ) (q : ℕ×ℕ) : ℝ :=
  if 0<q.1 ∧ 0<q.2 then e q.1*m q.2+m q.1*e q.2+e q.1*e q.2 else 0

def positiveErrorCost (m e : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ q∈antidiagonal n,costTerms m e q

theorem forcing_error_bound (p c : ℕ→Stage ν) (n : ℕ) (m e : ℕ→ℝ)
    (hm : ∀ i<n, ‖c i‖≤m i) (he : ∀ i<n, ‖p i-c i‖≤e i) :
    ‖forcing ν p n-forcing ν c n‖ ≤ positiveErrorCost m e n := by
  unfold forcing positiveErrorCost
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  have hs := mem_antidiagonal.mp hq
  by_cases h : 0<q.1 ∧ 0<q.2
  · simp only [costTerms,ite_eq_left h]
    have h₁ : q.1<n := by omega
    have h₂ : q.2<n := by omega
    refine (stageQuad_delta_bound ν _ _ _ _).trans ?_
    exact add_le_add (add_le_add
      (mul_le_mul (he _ h₁) (hm _ h₂) (norm_nonneg _) ((norm_nonneg _).trans (he _ h₁)))
      (mul_le_mul (hm _ h₁) (he _ h₂) (norm_nonneg _) ((norm_nonneg _).trans (hm _ h₁))))
      (mul_le_mul (he _ h₁) (he _ h₂) (norm_nonneg _) ((norm_nonneg _).trans (he _ h₁)))
  · simp [costTerms,h]

/-- Each returned residual bound supplies a new error cap. The forcing
correction uses only positive Taylor indices smaller than its output. -/
theorem finite_error_propagation (p c : ℕ→Stage ν) (N : ℕ) (m e r G : ℕ→ℝ)
    (h0 : ‖p 0-c 0‖≤e 0) (h1 : ‖p 1-c 1‖≤e 1)
    (hm : ∀ n≤N, ‖c n‖≤m n)
    (hG : ∀ n, 0≤G n)
    (hres : ∀ n, 2≤n → n≤N →
      ‖p n-c n‖≤G n*(r n+‖forcing ν p n-forcing ν c n‖))
    (hgate : ∀ n, 2≤n → n≤N → G n*(r n+positiveErrorCost m e n)≤e n) :
    ∀ n≤N, ‖p n-c n‖≤e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hh : 2≤n
    · refine (hres n hh hn).trans ((mul_le_mul_of_nonneg_left (add_le_add_right ?_ (r n)) (hG n)).trans
        (hgate n hh hn))
      exact forcing_error_bound ν p c n m e (fun k hk=>hm k (hk.le.trans hn))
        (fun k hk=>ih k hk (hk.le.trans hn))
    · interval_cases n
      · exact h0
      · exact h1

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
