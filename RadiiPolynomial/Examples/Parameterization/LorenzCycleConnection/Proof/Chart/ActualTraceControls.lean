import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceNumericsProof

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ActualChartParameters

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetsAB

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetsAAB

/-! The concrete type of the two chart observations consumed by the
checked finite matcher. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting Metric Finset

private theorem gates_pass (o : Label) :
    valueBudget o≤allowedValue o ∧ derivativeBudget o≤allowedDerivative o := by
  cases o
  · exact AB_trace_budgets
  · exact AAB_trace_budgets

theorem actual_trace_from_series_error (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ))
    (p : ℕ→Stage chartNu) (hp : Summable fun n=>‖p n‖)
    (herror : (∑' n,‖p n-approximate o n‖)≤
      (∑ n ∈ range (cutoff o+1),(errorCap o n:ℝ))+(tailRadius o:ℝ)) :
    let a := joinLayers chartNu p hp
    TraceControl (shootingSide o)
      (chartTrace chartNu a (omega x) (exponentReal x) (selectedNormal o))
      (chartTracePrime chartNu a (omega x) (selectedNormal o)) := by
  let ν := chartNu
  let a := joinLayers chartNu p hp
  let σ := selectedNormal o
  let f := referenceOmega (boundary o)
  let e := (coeffError o:ℝ)
  let D := (refMoment o 1:ℝ)
  let C := (refMoment o 2:ℝ)
  have hσ : |σ|≤1 := by cases o <;> norm_num [σ,selectedNormal]
  have hν : 1<(ν:ℝ) := by change (1:ℝ)<103/100; norm_num
  have hEq : shootingSide o=boundary o := by cases o <;> rfl
  have hErr (i : Fin 3) :
      let err := fun k => ‖collapsed ν (a i) σ k-referenceCoeff (boundary o) i k‖*(ν:ℝ)^k.natAbs
      Summable err ∧ (∑' k,err k)≤e := by
    have A := weighted_trace_distance ν p (approximate o) hp (approximate_summable o) i σ hσ
    let u := fun k => collapsed ν (a i) σ k
    let v := collapsedCenter o i
    let d := referenceCoeff (boundary o) i
    let f := fun k => ‖u k-v k‖*nu k
    let g := fun k => ‖v k-d k‖*nu k
    let h := fun k => ‖u k-d k‖*nu k
    have hs : Summable f := A.1
    have hg : Summable g := center_diff_weight_summable o i
    have hh (k : ℤ) : h k≤f k+g k := by
      unfold h f g
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) (by unfold nu;positivity)
    have hsum : Summable h := (hs.add hg).of_nonneg_of_le (fun n=>by unfold h nu; positivity) hh
    refine ⟨hsum,(hsum.tsum_le_tsum hh (hs.add hg)).trans ?_⟩
    rw [hs.tsum_add hg]
    have hh' : (∑' k,f k)≤ (∑ n ∈ range (cutoff o+1),(errorCap o n:ℝ))+(tailRadius o:ℝ) := A.2.trans herror
    have hm := weighted_center_displacement o i
    have he : (coeffError o:ℝ) =
      (∑ n ∈ range (cutoff o+1),(errorCap o n:ℝ))+(tailRadius o:ℝ)+(centeredDifference o:ℝ) := by
      simp only [coeffError,Rat.cast_add,Rat.cast_sum]
    rw [show e=(coeffError o:ℝ) from rfl,he]
    exact add_le_add hh' hm
  have hE : 0≤e := (tsum_nonneg (fun k=>mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _))).trans (hErr 0).2
  have hD : 0≤D := (tsum_nonneg fun k=>norm_nonneg _).trans (reference_first_moment o 0)
  have hC : 0≤C := (tsum_nonneg fun k=>norm_nonneg _).trans (reference_second_moment o 0)
  have hFreq := real_frequency_gap o x hx
  have hFreqNonneg : 0≤(frequencyGap o:ℝ) := (abs_nonneg _).trans hFreq
  have hActualAbs : |omega x|≤|((actualReferenceFrequency o:ℚ):ℝ)|+(rho o:ℝ) := by
    have h := frequency_ball_change o x hx
    calc
      _=|omega x-(actualReferenceFrequency o:ℝ)+(actualReferenceFrequency o:ℝ)| := by rw [sub_add_cancel]
      _≤_ := (abs_add_le _ _).trans (by linarith)
  have hRef : |f|≤(oldFrequencyHigh o:ℝ) := by
    have hp : (0:ℝ)<RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.periodQ (boundary o) := by exact_mod_cast period_positive o
    have hF : 0≤f := div_nonneg (by positivity) hp.le
    rw [abs_of_nonneg hF]
    exact (reference_frequency_interval o).2
  rw [hEq]
  apply trace_control_from_weighted ν a (omega x) (exponentReal x) σ hσ hν (boundary o)
    (referenceCoeff (boundary o)) f e D C (frozen_schedule (boundary o))
    (fun i=>(frozen_moments_summable (boundary o) i).1)
    (fun i=>(frozen_moments_summable (boundary o) i).2.1)
    (fun i=>(frozen_moments_summable (boundary o) i).2.2)
    (fun t i=>frozen_trace_exact (boundary o) i t)
    (fun t i=>frozen_traceprime_exact (boundary o) i t)
    (reference_first_moment o) (reference_second_moment o)
    (fun i=>(hErr i).1) (fun i=>(hErr i).2)
  · have H := mul_le_mul_of_nonneg_right hFreq hD
    have hV : (valueBudget o:ℝ)≤(allowedValue o:ℝ) := by exact_mod_cast (gates_pass o).1
    have hh : ((if (boundary o).val=0 then 1002/10^12 else 751/10^12:ℚ):ℝ) =
        (allowedValue o:ℝ) := by cases o <;> rfl
    rw [hh]
    exact (add_le_add le_rfl H).trans (by simpa only [valueBudget,Rat.cast_add,Rat.cast_mul,e,D] using hV)
  · have hδ : 0≤e/((ν:ℝ)-1) := div_nonneg hE (sub_nonneg.mpr hν.le)
    have h₁ := mul_le_mul_of_nonneg_right hActualAbs hδ
    have hD' : 0≤D+|f| * C := add_nonneg hD (mul_nonneg (abs_nonneg _) hC)
    have h₂ := mul_le_mul hFreq (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRef hC))
      hD' hFreqNonneg
    have hV : (derivativeBudget o:ℝ)≤(allowedDerivative o:ℝ) := by exact_mod_cast (gates_pass o).2
    have hh : ((if (boundary o).val=0 then 1343/10^10 else 544/10^10:ℚ):ℝ) =
        (allowedDerivative o:ℝ) := by cases o <;> rfl
    rw [hh]
    apply (add_le_add h₁ h₂).trans
    have hN : (ν:ℝ)-1=3/100 := by change (103/100:ℝ)-1=3/100; norm_num
    rw [hN]
    simp only [derivativeBudget,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_abs,
      Rat.cast_ofNat] at hV
    convert hV using 1; ring

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
