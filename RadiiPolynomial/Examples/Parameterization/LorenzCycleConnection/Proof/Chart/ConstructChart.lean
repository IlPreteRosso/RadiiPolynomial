import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartEquationLayers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartReality

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartErrorPropagation

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceDistance

/-! The actual chart construction from the exact two lead layers
and the validated triangular bounds. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset
variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def cappedLead (N : ℕ) (m e : ℕ→ℝ) (n : ℕ) : ℝ :=
  if 0<n ∧ n≤N then m n+e n else 0

private theorem low_support {a : ℕ→ℝ} (N : ℕ) : Summable (low N a) := by
  apply summable_of_ne_finset_zero (s:=range (N+1))
  intro n hn
  simp [low,show ¬n≤N from fun h=>hn (Finset.mem_range.mpr (by omega))]

private theorem lead_summable (N : ℕ) (m e : ℕ→ℝ) :
    Summable (cappedLead N m e) := by
  apply summable_of_ne_finset_zero (s:=range (N+1))
  intro n hn
  simp [cappedLead,show ¬n≤N from fun h=>hn (Finset.mem_range.mpr (by omega))]

private theorem conv_bounded (p c : ℕ→ℝ) (hnp : ∀ n, 0≤p n) (hnc : ∀ n, 0≤c n)
    (hc : ∀ n, p n≤c n) (n : ℕ) :
    conv p p n≤conv c c n :=
  sum_le_sum fun q _ => mul_le_mul (hc q.1) (hc q.2) (hnp q.2) (hnc q.1)

private theorem finite_error_sum (p c : ℕ→Stage ν) (N : ℕ) (e : ℕ→ℝ) (s : ℝ)
    (hp : Summable fun n=>‖p n‖) (hc : Summable fun n=>‖c n‖)
    (h : ∀ n≤N, ‖p n-c n‖≤e n) (hZero : ∀ n>N,c n=0)
    (hT : (∑' n, high N (positiveMass ν p) n)≤s) :
    (∑' n,‖p n-c n‖)≤(∑ n ∈ range (N+1),e n)+s := by
  let f n := ‖p n-c n‖
  have hf : f=low N f+high N (positiveMass ν p) := by
    funext n
    by_cases hL : n≤N
    · simp [low,high,hL,not_lt_of_ge hL]
    · have hG := lt_of_not_ge hL
      simp [f,low,high,hL,hG,hZero n hG,positiveMass,show n≠0 by omega]
  have hs : Summable fun n=>‖p n-c n‖ :=
    (hp.add hc).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>norm_sub_le _ _)
  have hsT : Summable (high N (positiveMass ν p)) := by
    apply hp.of_nonneg_of_le
    · intro n
      by_cases hN : N<n
      · simp [high,hN,positiveMass,show n≠0 by omega]
      · simp [high,hN]

    · intro n
      by_cases hN : N<n
      · simp [high,hN,positiveMass,show n≠0 by omega]
      · simp [high,hN]

  change (∑' n,f n)≤_
  rw [hf]
  simp only [Pi.add_apply]
  rw [(low_support (a:=f) N).tsum_add hsT,
    tsum_eq_sum (s:=range (N+1)) (f:=low N f)
      (fun n hn=>by simp [low, show ¬n≤N from fun h=>hn (Finset.mem_range.mpr (by omega))])]
  apply add_le_add _ hT
  refine sum_le_sum fun n hn=>?_
  have hN : n≤N := by have := mem_range.mp hn;omega
  simpa [low,hN,f] using h n hN

/-- Exact invariant Fourier–Taylor coefficients are constructed from the
returned triangular equations. The reported error is relative to the
common finite degree data. -/
theorem invariant_series_from_caps (a b : Stage ν) (ω ell : ℝ)
    (R : ℕ→Stage ν→L[ℂ]Stage ν) (c : ℕ→Stage ν) (N : ℕ) (hN : 1≤N)
    (m e res G : ℕ→ℝ) (C F tailG tailR momentG : ℝ)
    (ha : realStage ν a) (hb : realStage ν b)
    (h0 : ∀ i k, denominator ω ell 0 k*coeff a i k=coeff (cycleField ν a) i k)
    (h1 : HomologicalEq ω ell 1 (linearization ν a) b 0)
    (hRs : ∀ n≥2, ∀ x f, HomologicalEq ω ell n (linearization ν a) x f ↔ x=R n f)
    (hL : ∀ n≤N, ‖c n‖≤m n)
    (hE0 : ‖a-c 0‖≤e 0) (hE1 : ‖b-c 1‖≤e 1)
    (hc : ∀ n>N, c n=0)
    (hG : ∀ n, 0≤G n)
    (hER : let p := chartCoeffs ν a b R
      ∀ n, 2≤n → n≤N → ‖p n-c n‖≤G n*(res n+‖forcing ν p n-forcing ν c n‖))
    (hERgate : ∀ n, 2≤n → n≤N → G n*(res n+positiveErrorCost m e n)≤e n)
    (hC : 0≤C) (hT : 0≤tailG) (hR : 0≤tailR) (hM : 0≤momentG)
    (hTail : ∀ n>N, ‖R n‖≤tailG)
    (hMoment : ∀ n>N, (n:ℝ)*‖R n‖≤momentG)
    (hLead : (∑' n,cappedLead N m e n)≤C)
    (hForce : (∑' n, high N (conv (cappedLead N m e) (cappedLead N m e)) n)≤F)
    (hGate : tailG*(F+2*C*tailR+tailR^2)≤tailR) :
    let p := chartCoeffs ν a b R
    ∃ hp : Summable (fun n=>‖p n‖),
      ChartEquation ν (joinLayers ν p hp) ω ell ∧
      (∀ i, conjugateSymmetric ν (joinLayers ν p hp i)) ∧
      Summable (fun n:ℕ=>(n:ℝ)*‖p n‖) ∧
      (∑' n,‖p n-c n‖)≤(∑ n ∈ range (N+1),e n)+tailR := by
  let p := chartCoeffs ν a b R
  have hL0 : p 0=a := chart_zero ν a b R
  have hL1 : p 1=b := chart_one ν a b R
  have hE := finite_error_propagation ν p c N m e res G (by rw [hL0]; exact hE0) (by rwa [hL1]) hL hG hER hERgate
  let z := positiveMass ν p
  let v := cappedLead N m e
  have hDom (n : ℕ) : low N z n≤v n := by
    by_cases hn : 0<n ∧ n≤N
    · simp only [low,z,positiveMass,ite_eq_left hn.2,ite_eq_right hn.1.ne',v,cappedLead,ite_eq_left hn]
      calc
        _ = ‖(p n-c n)+c n‖ := by rw [sub_add_cancel]
        _ ≤ e n+m n := (norm_add_le _ _).trans (add_le_add (hE n hn.2) (hL n hn.2))
        _ = _ := add_comm _ _
    · by_cases hL : n≤N
      · have h0n : n=0 := by omega
        simp [v,cappedLead,low,z,positiveMass,h0n]
      · simp [v,cappedLead,low,hL]
  have hzNonneg (n) : 0≤low N z n := by unfold low; split_ifs <;> simp [z,positiveMass_nonneg]
  have hvNonneg (n) : 0≤v n := (hzNonneg n).trans (hDom n)
  have hV : Summable v := lead_summable N m e
  have hVconv : Summable (conv v v) := by
    unfold conv
    exact summable_sum_mul_antidiagonal_of_summable_norm'
      (hV.congr fun n=>(Real.norm_of_nonneg (hvNonneg n)).symm) hV
      (hV.congr fun n=>(Real.norm_of_nonneg (hvNonneg n)).symm) hV
  have convPos (g : ℕ→ℝ) (hg : ∀ n,0≤g n) (n : ℕ) : 0≤conv g g n :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hg _) (hg _)
  have hVhigh : Summable (high N (conv v v)) := by
    apply hVconv.of_nonneg_of_le
    · intro n; unfold high; split_ifs <;> first | exact convPos v hvNonneg n | exact le_rfl
    · intro n; unfold high; split_ifs <;> first | exact le_rfl | exact convPos v hvNonneg n
  have hForce' (n : ℕ) : high N (conv (low N z) (low N z)) n≤high N (conv v v) n := by
    unfold high
    split_ifs
    · exact conv_bounded _ _ hzNonneg hvNonneg hDom n
    · rfl
  have hhConv : Summable (high N (conv (low N z) (low N z))) := by
    apply hVhigh.of_nonneg_of_le _ hForce'
    intro n
    unfold high
    split_ifs <;> first | exact convPos (low N z) hzNonneg n | exact le_rfl
  have hS := chart_summability ν a b R N hN C F tailG tailR momentG hC hT hR hM hTail hMoment
    (((low_support N).tsum_le_tsum hDom hV).trans hLead)
    ((hhConv.tsum_le_tsum hForce' hVhigh).trans hForce) hGate
  obtain ⟨hp,hP1,hPT⟩ := hS
  refine ⟨hp,?_,?_,hP1,?_⟩
  · apply chart_equation_from_layers
    · simpa only [chart_zero ν a b R] using h0
    · intro n hn
      change HomologicalEq ω ell n (linearization ν (p 0)) (p n) (forcing ν p n)
      rw [hL0]
      by_cases hh : n=1
      · subst n
        rw [hL1,show forcing ν p 1=0 by
          unfold forcing
          apply sum_eq_zero
          intro q hq
          have hq' := mem_antidiagonal.mp hq
          simp [show ¬(0<q.1 ∧ 0<q.2) by omega]]
        exact h1
      · exact chart_layer_rows ν a b R ω ell _ (fun j hj y => (hRs j hj _ y).mpr rfl) n (by omega)
  · have hreal := chart_coeffs_real ν a b R ha hb ω ell hRs
    intro i n k
    simpa only [coeff_joinLayers,coeff] using hreal n i k
  · have hc' : Summable fun n=>‖c n‖ := by
      apply summable_of_ne_finset_zero (s:=range (N+1))
      intro n hn
      have h : N<n := by simp only [mem_range] at hn;omega
      simp [hc n h]
    exact finite_error_sum ν p c N e tailR hp hc' hE hc hPT

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
