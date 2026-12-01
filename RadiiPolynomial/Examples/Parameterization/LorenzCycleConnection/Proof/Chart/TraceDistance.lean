import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceControlBridge

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartLayers

/-! Comparing Taylor layers in their sum norm controls the weighted
Fourier trace at a fixed normal coordinate. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

private theorem sum_bound_by_stage (p : ℕ→Stage ν) (h : Summable fun n=>‖p n‖) (i : Fin 3) :
    Summable (fun q : ℤ×ℕ=> ‖coeff (p q.2) i q.1‖*(ν:ℝ)^q.1.natAbs) := by
  have h0 (n : ℕ) : ‖p n i‖≤‖p n‖ := by
    rw [stage_norm ν]
    exact Finset.single_le_sum (fun j _=>norm_nonneg _) (Finset.mem_univ i)
  have hs : Summable (fun q : ℕ×ℤ=> ‖coeff (p q.1) i q.2‖*(ν:ℝ)^q.2.natAbs) := by
    apply (summable_prod_of_nonneg (fun q : ℕ×ℤ => mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _))).mpr
    refine ⟨fun n=>component_weight_summable ν (p n) i,?_⟩
    simp_rw [component_weight_sum]
    exact h.of_nonneg_of_le (fun _=>norm_nonneg _) h0
  exact (Equiv.prodComm ℤ ℕ).summable_iff.mpr hs

theorem weighted_trace_distance (p c : ℕ→Stage ν)
    (hp : Summable fun n=>‖p n‖) (hc : Summable fun n=>‖c n‖)
    (i : Fin 3) (σ : ℝ) (hσ : |σ|≤1) :
    let err := fun k => ‖collapsed ν (joinLayers ν p hp i) σ k-
                     collapsed ν (joinLayers ν c hc i) σ k‖*(ν:ℝ)^k.natAbs
    Summable err ∧ (∑' k,err k)≤∑' n,‖p n-c n‖ := by
  let r := fun n=>p n-c n
  have hr : Summable fun n => ‖r n‖ :=
    (hp.add hc).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_sub_le _ _)
  let X := fun q : ℤ×ℕ=>‖coeff (r q.2) i q.1‖*(ν:ℝ)^q.1.natAbs
  have hX : Summable X := sum_bound_by_stage ν r hr i
  have hX_nonneg (q : ℤ×ℕ) : 0≤X q :=
    mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _)
  have hs := ((summable_prod_of_nonneg hX_nonneg).mp hX).2
  have hcσ (P : ℕ→Stage ν) (hP : Summable fun n=>‖P n‖) (k : ℤ) :
      Summable fun n => (σ:ℂ)^n *coeff (P n) i k := by
    have H := (sum_bound_by_stage ν P hP i).prod_factor k
    apply Summable.of_norm
    apply H.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg σ) hσ)).trans
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ Fact.out)
  let err k := ‖collapsed ν (joinLayers ν p hp i) σ k-
                collapsed ν (joinLayers ν c hc i) σ k‖*(ν:ℝ)^k.natAbs
  have he (k : ℤ) : err k≤∑' n, X (k,n) := by
    let a n := (σ:ℂ)^n*coeff (r n) i k
    have ha : Summable fun n => ‖a n‖ := by
      apply (hX.prod_factor k).of_nonneg_of_le (fun _=>norm_nonneg _)
      intro n
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg σ) hσ)).trans
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ Fact.out)
    have heq :
      collapsed ν (joinLayers ν p hp i) σ k-collapsed ν (joinLayers ν c hc i) σ k =
        ∑' n,a n := by
      unfold collapsed
      simp only [coeff_joinLayers]
      rw [←(hcσ p hp k).tsum_sub (hcσ c hc k)]
      apply tsum_congr
      intro n
      simp [a,r,coeff,PiLp.sub_apply,toRealSeq_sub,Pi.sub_apply,mul_sub]
    change ‖_‖*(ν:ℝ)^k.natAbs ≤ _
    rw [heq]
    calc
      _ ≤ (∑' n,‖a n‖)*(ν:ℝ)^k.natAbs :=
        mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm ha) (pow_nonneg ν.coe_pos.le _)
      _ = ∑' n,‖a n‖*(ν:ℝ)^k.natAbs := tsum_mul_right.symm
      _ ≤ ∑' n,X (k,n) := by
        refine (ha.mul_right _).tsum_le_tsum (fun n=> ?_) (hX.prod_factor k)
        dsimp [a,X]
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg σ) hσ))
          (pow_nonneg ν.coe_pos.le _)
  have hErr : Summable err := hs.of_nonneg_of_le
    (fun k=>mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _)) he
  refine ⟨hErr,(hErr.tsum_le_tsum he hs).trans ?_⟩
  rw [←hX.tsum_prod,←(Equiv.prodComm ℕ ℤ).tsum_eq]
  have h' : Summable (fun q : ℕ×ℤ=>X (q.2,q.1)) :=
    (Equiv.prodComm ℕ ℤ).summable_iff.mpr hX
  change (∑' q : ℕ×ℤ,X (q.2,q.1))≤_
  rw [h'.tsum_prod]
  have hh (n : ℕ) : (∑' k : ℤ, X (k,n))=‖r n i‖ := component_weight_sum ν (r n) i
  simp_rw [hh]
  have hb (n : ℕ) : ‖r n i‖≤‖r n‖ := by
    rw [stage_norm ν]
    exact Finset.single_le_sum (fun j _=>norm_nonneg _) (Finset.mem_univ i)
  exact (hr.of_nonneg_of_le (fun _=>norm_nonneg _) hb).tsum_le_tsum hb hr

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
