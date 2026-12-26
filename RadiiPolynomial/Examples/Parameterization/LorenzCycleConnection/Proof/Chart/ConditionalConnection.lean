import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.JoinOrbits

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceControlBridge

/-! The physical connection is the finite validated flight with the
unstable chart attached at its start and the stable chart at its end. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting Filter Set Metric
open scoped Topology

theorem physical_connection_from_charts (ν : PosReal) [Fact (1≤(ν:ℝ))]
    (A B : Fin 3→FT ν) (ωA ωB ellA ellB : ℝ)
    (eqA : ChartEquation ν A ωA ellA) (eqB : ChartEquation ν B ωB ellB)
    (symA : ∀ i, conjugateSymmetric ν (A i)) (symB : ∀ i, conjugateSymmetric ν (B i))
    (signA : 0<ellA) (signB : ellB<0)
    (traceA : TraceControl 0 (chartTrace ν A ωA ellA (-1)) (chartTracePrime ν A ωA (-1)))
    (traceB : TraceControl 1 (chartTrace ν B ωB ellB 1) (chartTracePrime ν B ωB 1)) :
    ∃ u ∈ ball normalCenter shootingRadius, ∃ γ : ℝ→Spatial,
      (∀ t, HasDerivAt γ (lorenz (γ t)) t) ∧
      γ 0 = chartTrace ν A ωA ellA (-1) (physicalCoordinates u unstablePhase) ∧
      γ (160 * flightStep u) = chartTrace ν B ωB ellB 1 (physicalCoordinates u stablePhase) ∧
      Tendsto (fun t => γ t-realTrajectory ν A ωA ellA 0 (physicalCoordinates u unstablePhase) t)
        atBot (𝓝 0) ∧
      Tendsto (fun t => γ t-realTrajectory ν B ωB ellB 0 (physicalCoordinates u stablePhase)
        (t-(160:ℝ)*flightStep u)) atTop (𝓝 0) := by
  obtain ⟨u,h⟩:=finite_matching_exists traceA traceB
  refine ⟨u,And.imp_right ?_ h⟩
  rintro ⟨γ,hγ,hA,hAB,hB⟩
  let d := (160:ℝ)*flightStep u
  let θA := physicalCoordinates u unstablePhase
  let θB := physicalCoordinates u stablePhase
  let l := realTrajectory ν A ωA ellA (-1) θA
  let r₀ := realTrajectory ν B ωB ellB 1 θB
  let r := fun t => r₀ (t-d)
  have hstep := (valid_step (u:=u) (ball_subset_closedBall (by simp only [h]))).1
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨g,hg,hgA,hgB⟩ := join_finite_arcs (by decide : (0:ℕ)<160) hstep γ
    (fun i t ht => (hγ i).2 t ht) hAB
  have hl : SolvesOn l (Iic 0) :=
    fun t ht => half_invariance_unstable ν A ωA ellA (-1) θA eqA symA (by norm_num) signA t ht
  have hr₀ : SolvesOn r₀ (Ici 0) :=
    fun t ht => half_invariance_stable ν B ωB ellB 1 θB eqB symB (by norm_num) signB t ht
  have hr : SolvesOn r (Ici d) := by
    have he : {t:ℝ | t-d∈Ici 0}=Ici d := by
      ext t; exact (sub_nonneg : 0≤t-d ↔ d≤t)
    rw [←he]
    exact translates_solution hr₀ d
  have hgA' : g 0=γ 0 0 := hgA
  have hlast : (⟨160-1,by decide⟩:Fin 160)=159 := Fin.ext (by decide)
  have hgB' : g d=γ 159 (flightStep u) := by simpa only [d,Nat.cast_ofNat,hlast] using hgB
  have heA : l 0=g 0 := (hgA'.trans hA).symm
  have heB : g d=r d := by
    change g d=r₀ (d-d)
    rw [sub_self]
    exact hgB'.trans hB
  let g₀ := joinAt 0 l g
  have hg₀ : SolvesOn g₀ (Iic d) := by
    rw [←Iic_union_Icc_eq_Iic hd.le]
    exact solves_joinAt (fun _ hx=>hx) (fun _ hx=>hx.1) hl hg (mem_Iic.mpr le_rfl) ⟨le_rfl,hd.le⟩ heA
  have hdr : g₀ d=r d := (joinAt_right l g hd.le heA).trans heB
  let C := joinAt d g₀ r
  have hC := solves_joinAt (fun _ hx=>hx) (fun _ hx=>hx) hg₀ hr (mem_Iic.mpr le_rfl) (mem_Ici.mpr le_rfl) hdr
  rw [Iic_union_Ici] at hC
  have hentry : C 0 = chartTrace ν A ωA ellA (-1) θA := by
    calc
      C 0 = g₀ 0 := joinAt_left g₀ r hd.le
      _ = g 0 := joinAt_right l g le_rfl heA
      _ = γ 0 0 := hgA'
      _ = _ := hA
  have hexit : C d = chartTrace ν B ωB ellB 1 θB := by
    calc
      C d = g₀ d := joinAt_left g₀ r le_rfl
      _ = g d := joinAt_right l g hd.le heA
      _ = γ 159 (flightStep u) := hgB'
      _ = _ := hB
  refine ⟨C,fun t => (hC t (mem_univ _)).hasDerivAt ?_,hentry,hexit,?_,?_⟩
  · simp
  · have hA := chart_asymptotic ν A ωA ellA (-1) θA (by norm_num)
      (tendsto_id.const_mul_atBot signA)
    apply hA.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    change l t-_ = C t-_
    rw [show C t=g₀ t from joinAt_left _ _ (ht.trans hd.le), show g₀ t=l t from joinAt_left _ _ ht]
  · have hB := chart_asymptotic ν B ωB ellB 1 θB (by norm_num)
      (tendsto_id.const_mul_atTop_of_neg signB)
    have hShift : Tendsto (fun t : ℝ => t-d) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+d)] with t ht
      linarith
    apply (hB.comp hShift).congr'
    filter_upwards [eventually_ge_atTop d] with t ht
    change r t-_ = C t-_
    rw [show C t=r t from joinAt_right _ _ ht hdr]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
