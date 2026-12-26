import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SpatialNorm
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelBound

/-! Hilbert–Schmidt transport for a localized multiplier followed by the
periodic-to-real discrepancy of an exponentially decaying kernel. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def derivativeErrorKernel (d : ℝ) (K v : ℝ → ℂ) (xy : ℝ × ℝ) : ℂ :=
  (Ioo (-d) d).indicator (fun x => v x*periodError d (fun y => K (x-y)) xy.2) xy.1

def derivativeEdgeMass (a d C x : ℝ) : ℝ :=
  C*(Real.exp (a*(x-d))+Real.exp (-a*(x+d)))

theorem derivativeErrorKernel_measurable (d : ℝ) {K v : ℝ → ℂ} (hK : Measurable K)
    (hv : Measurable v) : Measurable (derivativeErrorKernel d K v) := by
  let f := fun xy : ℝ × ℝ => K (xy.1-xy.2)
  let g := fun xy : ℝ × ℝ => ∑' j : ℤ, K (xy.1-(xy.2+(2*d)*(j:ℝ)))
  have hf : Measurable f := hK.comp (by fun_prop)
  have hg : Measurable g := Measurable.tsum fun j => hK.comp (by fun_prop)
  have he : derivativeErrorKernel d K v =
    (Prod.fst ⁻¹' Ioo (-d) d).indicator
      (fun xy => v xy.1*(f xy - (Prod.snd ⁻¹' Ioo (-d) d).indicator g xy)) := by rfl
  rw [he]
  exact Measurable.indicator ((hv.comp measurable_fst).mul
    (hf.sub (hg.indicator (measurable_snd measurableSet_Ioo)))) (measurable_fst measurableSet_Ioo)

private theorem derivative_exterior_pair {a d C x : ℝ}
    (hC : 0 ≤ C) (hx : x ∈ Ioo (-d) d) (K : ℝ → ℂ)
    (h : ∀ s, ‖K s‖ ≤ C*Real.exp (-a*|s|)) :
    (∀ y, d ≤ y → ‖K (x-y)‖ ≤ (derivativeEdgeMass a d C x)*Real.exp (-a*(y-d))) ∧
      (∀ y, y ≤ -d → ‖K (x-y)‖ ≤ (derivativeEdgeMass a d C x)*Real.exp (-a*(-d-y))) := by
  constructor
  · intro y hy
    have hp := h (x-y)
    rw [abs_of_nonpos (by linarith [hx.2] : x-y ≤ 0)] at hp
    have he : -a*-(x-y) = a*(x-d)+(-a*(y-d)) := by ring
    rw [he,Real.exp_add] at hp
    refine hp.trans ?_
    unfold derivativeEdgeMass
    have hpos := mul_nonneg (mul_nonneg hC (Real.exp_nonneg (-a*(x+d)))) (Real.exp_nonneg (-a*(y-d)))
    nlinarith only [hpos]
  · intro y hy
    have hp := h (x-y)
    rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x-y)] at hp
    have he : -a*(x-y) = -a*(x+d)+(-a*(-d-y)) := by ring
    rw [he,Real.exp_add] at hp
    refine hp.trans ?_
    unfold derivativeEdgeMass
    have hpos := mul_nonneg (mul_nonneg hC (Real.exp_nonneg (a*(x-d)))) (Real.exp_nonneg (-a*(-d-y)))
    nlinarith only [hpos]

theorem derivativeErrorKernel_sq_bound {a d C : ℝ} (ha : 0 < a) (hd : 0 < d) (hC : 0 ≤ C)
    (hexp : Real.exp (-a*d) ≤ 1/1000)
    (K v : ℝ → ℂ) (hK : Measurable K) (hv : Continuous v)
    (hdecay : ∀ s, ‖K s‖ ≤ C*Real.exp (-a*|s|)) :
    MemLp (derivativeErrorKernel d K v) 2 ((volume : Measure ℝ).prod volume) ∧
      (∫ xy, ‖derivativeErrorKernel d K v xy‖^2 ∂((volume : Measure ℝ).prod volume)) ≤
        (101/100)*(2/a)*(∫ x in Ioo (-d) d, ‖v x‖^2*(derivativeEdgeMass a d C x)^2) := by
  let e : ℝ × ℝ → ℂ := derivativeErrorKernel d K v
  let μ := (volume : Measure ℝ)
  let D := (101/100 : ℝ)*(2/a)
  let B := (Ioo (-d) d).indicator
    (fun x => D*(‖v x‖^2*(derivativeEdgeMass a d C x)^2))
  have hm : AEStronglyMeasurable e (μ.prod μ) :=
    (derivativeErrorKernel_measurable d hK hv.measurable).aestronglyMeasurable
  have hBc : Continuous (fun x => D*(‖v x‖^2*(derivativeEdgeMass a d C x)^2)) := by
    unfold derivativeEdgeMass
    fun_prop
  have hB : Integrable B μ := (integrable_indicator_iff measurableSet_Ioo).2
    (hBc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hRows (x : ℝ) : Integrable (fun y => ‖e (x,y)‖^2) μ ∧ (∫ y, ‖e (x,y)‖^2 ∂μ) ≤ B x := by
    by_cases hxy : x ∈ Ioo (-d) d
    · obtain ⟨hR,hL⟩ := derivative_exterior_pair hC hxy K hdecay
      obtain ⟨hp,hp'⟩ := periodError_norm_sq ha hd (show 0 ≤ derivativeEdgeMass a d C x from by
        unfold derivativeEdgeMass
        positivity) hexp (fun y => K (x-y)) (hK.comp (by fun_prop)) hR hL
      have hp2 := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).1 hp
      have he : (fun y => ‖e (x,y)‖^2) =
          fun y => ‖v x‖^2*‖periodError d (fun t => K (x-t)) y‖^2 := by
        funext y
        simp [e,derivativeErrorKernel,indicator_of_mem hxy,mul_pow]
      rw [he]
      refine ⟨hp2.const_mul _,?_⟩
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hp' (sq_nonneg _)).trans_eq (by
        unfold B D
        rw [indicator_of_mem hxy]
        ring)
    · have he : (fun y => ‖e (x,y)‖^2) = 0 := by
        funext y
        simp [e,derivativeErrorKernel,indicator_of_notMem hxy]
      rw [he]
      simp [B,indicator_of_notMem hxy]
  have hh : Integrable (fun xy => ‖e xy‖^2) (μ.prod μ) := by
    refine (integrable_prod_iff (hm.norm.pow 2)).2 ⟨Filter.Eventually.of_forall (fun x => (hRows x).1),?_⟩
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    apply hB.mono' (hm.norm.pow 2).integral_prod_right'
    apply Filter.Eventually.of_forall
    intro x
    change ‖(∫ y, ‖e (x,y)‖^(2 : ℕ) ∂μ)‖ ≤ B x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hRows x).2
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hh,?_⟩
  rw [integral_prod _ hh]
  refine (integral_mono hh.integral_prod_left hB (fun x => (hRows x).2)).trans_eq ?_
  unfold B D
  rw [integral_indicator measurableSet_Ioo,integral_const_mul]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
