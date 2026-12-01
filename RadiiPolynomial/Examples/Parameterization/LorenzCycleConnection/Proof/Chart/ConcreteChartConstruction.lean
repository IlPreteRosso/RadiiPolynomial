import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleReturns

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.BaseChartRows

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ConstructChart

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FiniteResidualSound

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TypedBudgetArithmetic

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ActualTraceControls

/-! Assemble each actual chart from the checked cycle, archived finite
return and rational Taylor error inequalities. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget

open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open RadiiPolynomial RadiiPolynomial.lpOneAlg Finset Metric

private theorem approximate_lead_eq (o : Label) (n : Fin 2) :
    approximate o n.val=layerSlice (centerState o) n := by
  apply stage_ext
  intro i k
  rw [approximate_rows,coeff_layerSlice]
  by_cases hk : k.natAbs≤100
  · let j : Fin dim := ⟨sourceIndex n.val i.val k,by
      have h₁:=n.isLt
      have h₂:=i.isLt
      unfold sourceIndex dim
      omega⟩
    have hj : indexOf (.mode n i k)=some j := by simp [indexOf,hk,j]
    rw [←slot_index hj,center_head_coeff]
    let p : Width := ⟨(k+100).toNat,by omega⟩
    have he : fourierMode p=k := by dsimp [fourierMode,p];omega
    have hh := imported_lead_rows o n i p
    rw [he] at hh
    rw [hh]
    simp [fieldAt,n.isLt,i.isLt,hk,coord,j]
  · rw [center_tail_coeff _ _ (index_none_mode.mpr (lt_of_not_ge hk))]
    simp [approx,hk]

private theorem cast_lead_sum (o : Label) :
    (∑' n, cappedLead (cutoff o) (fun n=>(capMass o 0 n:ℝ)) (fun n=>(errorCap o n:ℝ)) n) =
      (rationalLeadTotal o (masses o 0):ℝ) := by
  let N := cutoff o
  let f := cappedLead N (fun n=>(capMass o 0 n:ℝ)) (fun n=>(errorCap o n:ℝ))
  change (∑' n,f n)=_
  rw [tsum_eq_sum (s:=range (N+1)) (by
    intro n hn
    have h : ¬n≤N := by simp only [mem_range] at hn;omega
    simp [f,cappedLead,h])]
  simp only [rationalLeadTotal,Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  by_cases h : 0<n ∧ n≤N <;> simp [f,cappedLead,rationalLead,h,N,capMass,readCap]

private theorem cast_force_sum (o : Label) :
    let h := cappedLead (cutoff o) (fun n=>(capMass o 0 n:ℝ)) (fun n=>(errorCap o n:ℝ))
    (∑' n,high (cutoff o) (conv h h) n) =
      (rationalTailForcing o (masses o 0):ℝ) := by
  let N := cutoff o
  let h := cappedLead N (fun n=>(capMass o 0 n:ℝ)) (fun n=>(errorCap o n:ℝ))
  have he (n : ℕ) : h n=(rationalLead o (masses o 0) n:ℝ) := by
    by_cases hg : 0<n ∧ n≤N <;> simp [h,cappedLead,rationalLead,hg,N,capMass,readCap]
  have hs (n : ℕ) (hn : 2*N<n) : conv h h n=0 := by
    unfold conv
    apply sum_eq_zero
    intro q hq
    have H := mem_antidiagonal.mp hq
    by_cases hq' : N<q.1
    · simp [h,cappedLead,not_le.mpr hq']
    · have hz : N<q.2 := by omega
      simp [h,cappedLead,not_le.mpr hz]
  change (∑' n,high N (conv h h) n)=_
  rw [tsum_eq_sum (s:=range (2*N+1)) (by
    intro n hn
    have hN : 2*N<n := by simp only [mem_range] at hn;omega
    simp [high,hs n hN])]
  simp only [rationalTailForcing,Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  by_cases hh : N<n
  · simp [high,hh,rationalForce,conv,he,N]
  · simp [high,hh,N]

private theorem cast_error_cross (o : Label) (n : ℕ) :
    positiveErrorCost (fun n=>(capMass o 0 n:ℝ)) (fun n=>(errorCap o n:ℝ)) n =
      (rationalErrorCross o (masses o 0) n:ℝ) := by
  simp only [positiveErrorCost,rationalErrorCross,Rat.cast_sum]
  apply sum_congr rfl
  intro q _
  unfold costTerms
  split_ifs <;> simp [capMass,readCap]

theorem build_actual_boundary (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ))
    (hz : lorenzRows o x=0) (real : mirrorX x=x) :
    Nonempty (CheckedBoundary o x) := by
  let c := approximate o
  let a := layerSlice x 0
  let b := layerSlice x 1
  let w := omega x
  let l := exponentReal x
  let N := cutoff o
  let m := fun n => (capMass o 0 n:ℝ)
  let e := fun n => (errorCap o n:ℝ)
  let g := fun n => if n≤N then (returnCap o n:ℝ) else 0
  let res := fun n => (rationalNormResidual o (masses o 0) (masses o 1) (residualBudgets o) n:ℝ)
  let C := (rationalLeadTotal o (masses o 0):ℝ)
  let F := (rationalTailForcing o (masses o 0):ℝ)
  let tail := (tailRadius o:ℝ)
  let G := (tailCap o:ℝ)
  have hN : 1≤N := by cases o <;> decide
  have H0 := sampled_concrete_return o x hx
  obtain ⟨R,hR,hSmall,hTail,M,hM,hMoment⟩ := complete_order_returns chartNu o w l
    (linearization chartNu a) (absolute_rate_enclosure o x hx) (real_field_bound o x hx) H0
  obtain ⟨hBase,hFrame⟩ := actual_base_chart_rows o x hz real
  have hA : realStage chartNu a := fun i k=>slice_symmetry real 0 i k
  have hB : realStage chartNu b := fun i k=>slice_symmetry real 1 i k
  have hG := typed_gate o
  obtain ⟨hE0,hE1,hRt,hGt,hC,hGate,hPoint⟩ := hG
  have hDis (n : Fin 2) :
      ‖layerSlice x n-c n.val‖≤(rho o:ℝ) := by
    rw [show c n.val = layerSlice (centerState o) n from approximate_lead_eq o n]
    refine (slice_error_le x (centerState o) n).trans ?_
    simpa only [mem_closedBall,dist_eq_norm,show correctionRadius o=rho o by cases o <;> rfl] using hx
  have h0 : ‖a-c 0‖≤e 0 := (hDis 0).trans (Rat.cast_le.mpr hE0)
  have h1 : ‖b-c 1‖≤e 1 := (hDis 1).trans (Rat.cast_le.mpr hE1)
  have hReturn0 (n : ℕ) : 0≤g n := by
    by_cases hn : n≤N
    · have he := (hPoint ⟨n,by omega⟩).1
      simp only [g,ite_eq_left hn]
      exact Rat.cast_nonneg.mpr he
    · simp [g,hn]
  have hpGate (n : ℕ) (hh : 2≤n) (hn : n≤N) :
      g n*(res n+positiveErrorCost m e n)≤e n := by
    have he := (hPoint ⟨n,by omega⟩).2 hh
    simp only [g,ite_eq_left hn,m,e,cast_error_cross o n,res]
    exact_mod_cast he
  have hω := frequency_ball_change o x hx
  have hRate := rate_ball_change o x hx
  let p := chartCoeffs chartNu a b R
  have hStep (n : ℕ) (hh : 2≤n) (hn : n≤N) :
      ‖p n-c n‖≤g n*(res n+‖forcing chartNu p n-forcing chartNu c n‖) := by
    have hpEq := chart_layer_rows chartNu a b R w l (linearization chartNu a)
      (fun j hj y=>(hR j hj _ y).mpr rfl) n hh
    have hr := reference_residual_rows o hh
    have hB : ‖a-centerLayer o‖≤(rho o:ℝ) := by
      change ‖layerSlice x 0-layerSlice (centerState o) 0‖≤_
      rw [←approximate_lead_eq o 0]
      exact hDis 0
    have hR' : ‖R n‖≤g n := by simpa only [g,ite_eq_left hn] using hSmall n hh hn
    have h := homological_error_bound chartNu a (centerLayer o) (p n) (c n)
      (approximateEuler o n) (forcing chartNu p n) (forcing chartNu c n) (residualStage o n)
      w (actualReferenceFrequency o:ℝ) l (nominalRate o) n (R n) (g n) (rho o:ℝ)
      hR' (fun x f => (hR n hh x f).mp) hpEq hr (approximateEuler_rows o n) hω hRate hB
    apply h.trans
    have h_rho : 0≤(rho o:ℝ) := (abs_nonneg _).trans hω
    have h1 := mul_le_mul_of_nonneg_left (approximate_mass o n) (by positivity : (0:ℝ)≤(n+2:ℕ))
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (approximateEuler_mass o n) h1) h_rho
    have h3 := add_le_add (residual_mass o n) h2
    apply mul_le_mul_of_nonneg_left _ (hReturn0 n)
    exact add_le_add (by simpa [res,rationalNormResidual,readCap,capMass,centerResidualCap] using h3) le_rfl
  have hLead : (∑' n,cappedLead N m e n)≤C := le_of_eq (cast_lead_sum o)
  have hForce : (∑' n,high N (conv (cappedLead N m e) (cappedLead N m e)) n)≤F :=
    le_of_eq (cast_force_sum o)
  have hT : G*(F+2*C*tail+tail^2)≤tail := by
    change (tailCap o:ℝ)*((rationalTailForcing o (masses o 0):ℝ)+
      2*(rationalLeadTotal o (masses o 0):ℝ)*(tailRadius o:ℝ)+(tailRadius o:ℝ)^2)≤(tailRadius o:ℝ)
    exact_mod_cast hGate
  obtain ⟨hp,hEquation,hSymm,_,hReach⟩ :=
    invariant_series_from_caps chartNu a b w l R c N hN m e res g C F G tail M hA hB hBase hFrame hR
      (fun n _=>approximate_mass o n) h0 h1 (fun n hn=>approximate_above_degree o (by
        have h : 22≤N := by cases o <;> decide
        omega)) hReturn0 hStep hpGate
      (Rat.cast_nonneg.mpr hC) (Rat.cast_nonneg.mpr hGt) (Rat.cast_nonneg.mpr hRt) hM
      hTail hMoment hLead hForce hT
  let A := joinLayers chartNu p hp
  have hLead (n : Fin 2) (i : Fin 3) (k : ℤ) :
      toRealSeq (A i) (n.val,k)=coeffRow x n i k := by
    rw [show toRealSeq (A i) (n.val,k)=coeff (p n.val) i k from rfl]
    fin_cases n
    · rw [show p 0=a from chart_zero chartNu a b R,coeff_layerSlice]
      rfl
    · rw [show p 1=b from chart_one chartNu a b R,coeff_layerSlice]
      rfl
  exact ⟨⟨A,hLead,hEquation,hSymm,actual_trace_from_series_error o x hx p hp hReach⟩⟩

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
