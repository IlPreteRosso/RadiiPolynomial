import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.PhysicalChart

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceBounds

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ReferenceCharts

/-! Contracting the normal coordinate produces a bilateral Fourier
trace. The matching control is consumed in physical phase. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open scoped Topology

variable (ν : PosReal) [Fact (1≤(ν:ℝ))]

def collapsed (a : FT ν) (σ : ℝ) (k : ℤ) : ℂ :=
  ∑' n : ℕ, ((σ:ℂ)^n)*toRealSeq a (n,k)

private theorem collapse_summable (a : FT ν) (σ : ℝ) (hσ : |σ|≤1) :
    Summable (fun p : ℤ×ℕ => ‖((σ:ℂ)^p.2)*toRealSeq a (p.2,p.1)‖) := by
  have h := (Equiv.prodComm ℤ ℕ).summable_iff.mpr (ft_abs_summable ν a)
  refine h.of_nonneg_of_le (fun _=>norm_nonneg _) fun p => ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg σ) hσ)

private theorem collapse_frequency_summable (a : FT ν) (σ : ℝ) (hσ : |σ|≤1) :
    Summable (fun k : ℤ => ‖collapsed ν a σ k‖*(ν:ℝ)^k.natAbs) := by
  let f := fun p : ℤ×ℕ => ‖((σ:ℂ)^p.2)*toRealSeq a (p.2,p.1)‖*(ν:ℝ)^p.1.natAbs
  have h0 : Summable (fun p : ℕ×ℤ => ‖toRealSeq a p‖*(ν:ℝ)^p.2.natAbs) := by
    apply (summable_norm a).congr
    intro p
    rw [norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight]
    simp [prodWeight,tWeight,fWeight]
  have hf : Summable f := by
    apply ((Equiv.prodComm ℤ ℕ).summable_iff.mpr h0).of_nonneg_of_le
    · intro p; exact mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _)
    · intro p
      dsimp [f]
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg σ) hσ))
        (pow_nonneg ν.coe_pos.le _)
  have hfOuter := ((summable_prod_of_nonneg (fun q : ℤ×ℕ=>show 0≤f q from mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _))).mp hf).2
  apply hfOuter.of_nonneg_of_le
  · intro k; exact mul_nonneg (norm_nonneg _) (pow_nonneg ν.coe_pos.le _)
  · intro k
    rw [show (∑' n : ℕ, f (k,n)) =
        (∑' n : ℕ, ‖((σ:ℂ)^n)*toRealSeq a (n,k)‖)*(ν:ℝ)^k.natAbs by dsimp [f];rw [tsum_mul_right]]
    exact mul_le_mul_of_nonneg_right
      (norm_tsum_le_tsum_norm ((collapse_summable ν a σ hσ).prod_factor k))
      (pow_nonneg ν.coe_pos.le _)

theorem collapsed_abs_summable (a : FT ν) (σ : ℝ) (hσ : |σ|≤1) :
    Summable fun k => ‖collapsed ν a σ k‖ := by
  refine (collapse_frequency_summable ν a σ hσ).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun k => ?_
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ Fact.out)

theorem collapsed_deriv_summable (a : FT ν) (σ : ℝ) (hσ : |σ|≤1)
    (hν : 1<(ν:ℝ)) :
    Summable fun k => ‖RadiiPolynomial.Fourier.derivCoeff (collapsed ν a σ) k‖ := by
  apply ((collapse_frequency_summable ν a σ hσ).div_const ((ν:ℝ)-1)).of_nonneg_of_le
    (fun _=>norm_nonneg _)
  intro k
  change ‖RadiiPolynomial.Fourier.derivCoeff (collapsed ν a σ) k‖ ≤
    (‖collapsed ν a σ k‖*(ν:ℝ)^k.natAbs)/((ν:ℝ)-1)
  rw [RadiiPolynomial.Fourier.norm_derivCoeff,mul_div_assoc]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right (geom_weight_majorizes_mode hν k) (norm_nonneg (collapsed ν a σ k))

theorem collapsed_trace (a : FT ν) (ω ell σ θ : ℝ) (hσ : |σ|≤1) :
    (complexTrajectory ν a ω ell σ θ 0).re=trace (collapsed ν a σ) ω θ := by
  change (∑' p : ℕ×ℤ, toRealSeq a p*flowChar ω ell σ θ 0 p).re=_
  calc
    _ = (∑' p : ℤ×ℕ, ((σ:ℂ)^p.2)*toRealSeq a (p.2,p.1)*
          Complex.exp ((p.1:ℂ)*((ω*θ:ℝ):ℂ)*Complex.I)).re := by
      congr 1
      rw [←(Equiv.prodComm ℤ ℕ).tsum_eq]
      apply tsum_congr
      rintro ⟨k,n⟩
      simp only [Equiv.prodComm_apply,Prod.swap_prod_mk,flowChar,Complex.ofReal_zero,mul_zero,zero_add,Complex.ofReal_mul]
      ring_nf
    _ = _ := by
      have h : Summable fun p : ℤ×ℕ => ((σ:ℂ)^p.2)*toRealSeq a (p.2,p.1)*
          Complex.exp ((p.1:ℂ)*((ω*θ:ℝ):ℂ)*Complex.I) := by
        apply Summable.of_norm
        refine (collapse_summable ν a σ hσ).congr fun p => ?_
        rw [norm_mul _ (Complex.exp _),RadiiPolynomial.Fourier.norm_exp_mul_I,mul_one]
      rw [h.tsum_prod]
      change Complex.re (∑' k : ℤ, ∑' n : ℕ, ((σ:ℂ)^n)*toRealSeq a (n,k)*
        Complex.exp ((k:ℂ)*((ω*θ:ℝ):ℂ)*Complex.I)) =
        Complex.re (∑' k : ℤ, collapsed ν a σ k * Complex.exp ((k:ℂ)*((ω*θ:ℝ):ℂ)*Complex.I))
      congr 1
      apply tsum_congr
      intro k
      rw [tsum_mul_right]
      rfl

def chartTrace (a : Fin 3→FT ν) (ω ell σ θ : ℝ) : Spatial :=
  realTrajectory ν a ω ell σ θ 0

def chartTracePrime (a : Fin 3→FT ν) (ω σ θ : ℝ) : Spatial :=
  fun i => traceDeriv (collapsed ν (a i) σ) ω θ

theorem chartTrace_hasDerivAt (a : Fin 3→FT ν) (ω ell σ θ : ℝ) (hσ : |σ|≤1)
    (hν : 1<(ν:ℝ)) :
    HasDerivAt (chartTrace ν a ω ell σ) (chartTracePrime ν a ω σ θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  simp_rw [chartTrace,realTrajectory,collapsed_trace ν _ _ _ _ _ hσ]
  exact trace_hasDerivAt (collapsed_deriv_summable ν (a i) σ hσ hν) ω θ

/-- The quantitative interface consumed by the finite matching theorem
uses the actual frozen reference, a common weighted error and two
moments of that reference. -/
theorem trace_control_from_weighted (a : Fin 3→FT ν) (ω ell σ : ℝ)
    (hσ : |σ|≤1) (hν : 1<(ν:ℝ))
    (side : Boundary) (d : Fin 3→ℤ→ℂ) (ω₀ E D₁ D₂ : ℝ)
    (hp : ∀ t, (phaseBox side true).Contains t → |t|≤1)
    (hd₀ : ∀ i, Summable fun k => ‖d i k‖)
    (hd₁ : ∀ i, Summable fun k => ‖RadiiPolynomial.Fourier.derivCoeff (d i) k‖)
    (hd₂ : ∀ i, Summable fun k => ‖RadiiPolynomial.Fourier.derivCoeff
      (RadiiPolynomial.Fourier.derivCoeff (d i)) k‖)
    (href : ∀ t i, trace (d i) ω₀ t=finiteTrace side t i)
    (hprime : ∀ t i, traceDeriv (d i) ω₀ t=finiteTracePrime side t i)
    (hD₁ : ∀ i, (∑' k, ‖RadiiPolynomial.Fourier.derivCoeff (d i) k‖)≤D₁)
    (hD₂ : ∀ i, (∑' k, ‖RadiiPolynomial.Fourier.derivCoeff
      (RadiiPolynomial.Fourier.derivCoeff (d i)) k‖)≤D₂)
    (he : ∀ i, Summable fun k => ‖collapsed ν (a i) σ k-d i k‖*(ν:ℝ)^k.natAbs)
    (hE : ∀ i, (∑' k, ‖collapsed ν (a i) σ k-d i k‖*(ν:ℝ)^k.natAbs)≤E)
    (value : E + |ω-ω₀| * D₁ ≤ ((if side.val=0 then 1002/10^12 else 751/10^12:ℚ):ℝ))
    (derivative : |ω| * (E/((ν:ℝ)-1)) + |ω-ω₀| * (D₁+ |ω₀| * D₂) ≤
      ((if side.val=0 then 1343/10^10 else 544/10^10:ℚ):ℝ)) :
    TraceControl side (chartTrace ν a ω ell σ) (chartTracePrime ν a ω σ) := by
  refine ⟨fun t _ => chartTrace_hasDerivAt ν a ω ell σ t hσ hν,?_,?_⟩
  · intro t ht
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    change ‖(complexTrajectory ν (a i) ω ell σ t 0).re-finiteTrace side t i‖ ≤ _
    rw [collapsed_trace ν _ _ _ _ _ hσ,←href,Real.norm_eq_abs]
    exact (trace_value_budget ν hν (collapsed_abs_summable ν (a i) σ hσ) (hd₀ i)
      (he i) (hE i) (hd₁ i) (hD₁ i) ω ω₀ t (hp t ht)).trans value
  · intro t ht
    apply (pi_norm_le_iff_of_nonempty _).2
    intro i
    change ‖traceDeriv (collapsed ν (a i) σ) ω t-finiteTracePrime side t i‖≤_
    rw [←hprime,Real.norm_eq_abs]
    exact (trace_derivative_budget ν hν (collapsed_deriv_summable ν (a i) σ hσ hν)
      (hd₁ i) (hd₂ i) (he i) (hE i) (hD₁ i) (hD₂ i) ω ω₀ t (hp t ht)).trans derivative

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
