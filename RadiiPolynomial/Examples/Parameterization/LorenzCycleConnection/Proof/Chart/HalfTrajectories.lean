import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.PhysicalChart

/-! Each invariant chart parameterizes a one-sided Lorenz orbit all
the way to its selected boundary point, with exponential convergence
to the phase-shifted zero section. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Topology
open Filter Set

variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

theorem half_invariance_unstable (a : Fin 3→FT ν) (ω ell σ θ : ℝ)
    (h : ChartEquation ν a ω ell) (symm : ∀ i, conjugateSymmetric ν (a i))
    (hσ : |σ|≤1) (hEll : 0<ell) (t : ℝ) (ht : t≤0) :
    HasDerivWithinAt (realTrajectory ν a ω ell σ θ)
      (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (realTrajectory ν a ω ell σ θ t)) (Iic 0) t := by
  let f := realTrajectory ν a ω ell σ θ
  have hSide : ∀ v∈Iio (0:ℝ), ell*v≤0 := fun v hv =>
    mul_nonpos_of_nonneg_of_nonpos hEll.le (mem_Iio.mp hv).le
  have hO (v : ℝ) (hv : v∈Iio (0:ℝ)) :
      HasDerivAt f (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (f v)) v :=
    physical_invariance ν a ω ell σ θ h symm hσ _ isOpen_Iio
      (convex_Iio _).isPreconnected hSide hv
  by_cases hz : t=0
  · subst t
    have hc : ContinuousWithinAt f (Iic 0) 0 :=
      (realTrajectory_continuousOn ν a ω ell σ θ hσ 0 (by simp)).mono
        (fun v hv => mul_nonpos_of_nonneg_of_nonpos hEll.le (mem_Iic.mp hv))
    have hL : Continuous RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz := by
      unfold RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz
      fun_prop
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun v hv => (hO v hv).differentiableAt.differentiableWithinAt)
      (hc.mono Iio_subset_Iic_self) self_mem_nhdsWithin
    have he : (fun v => deriv f v) =ᶠ[nhdsWithin 0 (Iio 0)]
        fun v => RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (f v) :=
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun v hv => (hO v hv).deriv
    exact (hL.continuousAt.tendsto.comp (hc.mono Iio_subset_Iic_self)).congr' he.symm
  · exact (hO t ((lt_of_le_of_ne ht hz) : t < 0)).hasDerivWithinAt

theorem half_invariance_stable (a : Fin 3→FT ν) (ω ell σ θ : ℝ)
    (h : ChartEquation ν a ω ell) (symm : ∀ i, conjugateSymmetric ν (a i))
    (hσ : |σ|≤1) (hEll : ell<0) (t : ℝ) (ht : 0≤t) :
    HasDerivWithinAt (realTrajectory ν a ω ell σ θ)
      (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (realTrajectory ν a ω ell σ θ t)) (Ici 0) t := by
  let f := realTrajectory ν a ω ell σ θ
  have hSide : ∀ v∈Ioi (0:ℝ), ell*v≤0 := fun v hv =>
    mul_nonpos_of_nonpos_of_nonneg hEll.le (mem_Ioi.mp hv).le
  have hO (v : ℝ) (hv : v∈Ioi (0:ℝ)) :
      HasDerivAt f (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (f v)) v :=
    physical_invariance ν a ω ell σ θ h symm hσ _ isOpen_Ioi
      (convex_Ioi _).isPreconnected hSide hv
  by_cases hz : t=0
  · subst t
    have hc : ContinuousWithinAt f (Ici 0) 0 :=
      (realTrajectory_continuousOn ν a ω ell σ θ hσ 0 (by simp)).mono
        (fun v hv => mul_nonpos_of_nonpos_of_nonneg hEll.le (mem_Ici.mp hv))
    have hL : Continuous RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz := by
      unfold RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz
      fun_prop
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun v hv => (hO v hv).differentiableAt.differentiableWithinAt)
      (hc.mono Ioi_subset_Ici_self) self_mem_nhdsWithin
    have he : (fun v => deriv f v) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun v => RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.lorenz (f v) :=
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun v hv => (hO v hv).deriv
    exact (hL.continuousAt.tendsto.comp (hc.mono Ioi_subset_Ici_self)).congr' he.symm
  · exact (hO t ((lt_of_le_of_ne ht (Ne.symm hz)) : 0<t)).hasDerivWithinAt

private theorem flowChar_difference (ω ell σ θ t : ℝ) (hσ : |σ|≤1) (ht : ell*t≤0)
    (p : ℕ×ℤ) :
    ‖flowChar ω ell σ θ t p-flowChar ω ell 0 θ t p‖≤Real.exp (ell*t) := by
  rcases p with ⟨n,k⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [flowChar,Real.exp_nonneg]
  · have h0 : flowChar ω ell 0 θ t (n,k)=0 := by simp [flowChar,zero_pow hn.ne']
    rw [h0,sub_zero,norm_flowChar]
    apply (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (abs_nonneg σ) hσ)).trans
    apply Real.exp_le_exp.mpr
    change (n:ℝ)*ell*t≤ell*t
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonpos_right (show (1:ℝ)≤n by exact_mod_cast hn) ht

theorem complexTrajectory_decay (a : FT ν) (ω ell σ θ t : ℝ) (hσ : |σ|≤1) (ht : ell*t≤0) :
    ‖complexTrajectory ν a ω ell σ θ t-complexTrajectory ν a ω ell 0 θ t‖≤
      Real.exp (ell*t)*(∑' p : ℕ×ℤ, ‖toRealSeq a p‖) := by
  have hS (s : ℝ) (hs : |s|≤1) :
      Summable (fun p => toRealSeq a p*flowChar ω ell s θ t p) := by
    apply Summable.of_norm
    apply (ft_abs_summable ν a).of_nonneg_of_le (fun _=>norm_nonneg _)
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_flowChar_le_one hs ht p)
  have hp (p : ℕ×ℤ) :
      ‖toRealSeq a p*flowChar ω ell σ θ t p-toRealSeq a p*flowChar ω ell 0 θ t p‖≤
         Real.exp (ell*t)*‖toRealSeq a p‖ := by
    rw [←mul_sub,norm_mul,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (flowChar_difference ω ell σ θ t hσ ht p) (norm_nonneg _)
  have hs := (ft_abs_summable ν a).mul_left (Real.exp (ell*t))
  rw [complexTrajectory,complexTrajectory,←(hS σ hσ).tsum_sub (hS 0 (by simp)),←tsum_mul_left]
  exact norm_tsum_le_tsum_norm ((hs.of_nonneg_of_le (fun _=>norm_nonneg _) hp)) |>.trans
    ((hs.of_nonneg_of_le (fun _=>norm_nonneg _) hp).tsum_le_tsum hp hs)

/-- Stable or unstable asymptotic return to the zero section with
the same advancing physical phase. -/
theorem chart_asymptotic (a : Fin 3→FT ν) (ω ell σ θ : ℝ) (hσ : |σ|≤1)
    {l : Filter ℝ} (he : Tendsto (ell * ·) l atBot) :
    Tendsto (fun t => realTrajectory ν a ω ell σ θ t-realTrajectory ν a ω ell 0 θ t) l (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hSide : ∀ᶠ t in l, ell*t≤0 := he.eventually (eventually_le_atBot (0:ℝ))
  change Tendsto (fun t => (complexTrajectory ν (a i) ω ell σ θ t).re -
    (complexTrajectory ν (a i) ω ell 0 θ t).re) l (𝓝 0)
  apply squeeze_zero_norm' (a:=fun t => Real.exp (ell*t)*(∑' p : ℕ×ℤ, ‖toRealSeq (a i) p‖))
  · filter_upwards [hSide] with t ht
    rw [←Complex.sub_re,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (complexTrajectory_decay ν (a i) ω ell σ θ t hσ ht)
  · simpa using (Real.tendsto_exp_atBot.comp he).mul_const
      (∑' p : ℕ×ℤ, ‖toRealSeq (a i) p‖)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
