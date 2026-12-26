import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GaussianBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

private def radius : ℝ := 10^11

private def positiveEnvelope (x : ℝ) : ℝ :=
  (Icc (0 : ℝ) 8).indicator (fun _ => 1320) x +
    (Ioc (8 : ℝ) radius).indicator (fun x => (44/5)*x^(-1/2 : ℝ)) x +
      (Ioi radius).indicator (fun x => (44/5)*radius*x^(-3/2 : ℝ)) x

def gaussianEnvelope (x : ℝ) : ℝ := positiveEnvelope |x|

private theorem positiveEnvelope_nonneg (x : ℝ) : 0 ≤ positiveEnvelope x := by
  unfold positiveEnvelope
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact indicator_nonneg (fun _ _ => by norm_num) _
  · apply indicator_nonneg
    intro y hy
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg ((by norm_num : (0 : ℝ) ≤ 8).trans hy.1.le) _)
  · apply indicator_nonneg
    intro y hy
    exact mul_nonneg (by norm_num [radius])
      (Real.rpow_nonneg (le_trans (by norm_num [radius]) (show radius < y from hy).le) _)

theorem gaussianEnvelope_even : Function.Even gaussianEnvelope := by intro x; simp [gaussianEnvelope]

private theorem integral_positiveEnvelope : Integrable positiveEnvelope ∧
    (∫ x, positiveEnvelope x) ≤ 15*10^6 := by
  let a := (Icc (0 : ℝ) 8).indicator (fun _ => (1320 : ℝ))
  let b := (Ioc (8 : ℝ) radius).indicator (fun x => (44/5)*x^(-1/2 : ℝ))
  let c := (Ioi radius).indicator (fun x => (44/5)*radius*x^(-3/2 : ℝ))
  have hR : 0 < radius := by norm_num [radius]
  have h8R : (8 : ℝ) ≤ radius := by norm_num [radius]
  have ha : Integrable a := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 8)) := ⟨by simp [Real.volume_Icc]⟩
    exact integrable_const _
  have hb0 : IntegrableOn (fun x : ℝ => x^(-1/2 : ℝ)) (Ioc 8 radius) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1/2 : ℝ)>-1) (a:=8) (b:=radius)).1
  have hb : Integrable b := (integrable_indicator_iff measurableSet_Ioc).2 (hb0.const_mul _)
  have hc0 : IntegrableOn (fun x : ℝ => x^(-3/2 : ℝ)) (Ioi radius) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hc : Integrable c := (integrable_indicator_iff measurableSet_Ioi).2 (hc0.const_mul _)
  refine ⟨(ha.add hb).add hc,?_⟩
  have haI : ∫ x, a x = 10560 := by
    unfold a
    rw [integral_indicator measurableSet_Icc]
    simp [measureReal_def,Real.volume_Icc]
    norm_num
  have hbI : (∫ x, b x) ≤ (44/5)*(2*Real.sqrt radius) := by
    unfold b
    rw [integral_indicator measurableSet_Ioc,integral_const_mul,
      ← intervalIntegral.integral_of_le h8R,integral_rpow (Or.inl (by norm_num : (-1/2 : ℝ)>-1))]
    have hE : (-1/2 : ℝ)+1=1/2 := by norm_num
    rw [hE,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    linarith [Real.sqrt_nonneg (8:ℝ)]
  have hcI : (∫ x, c x) ≤ (44/5)*(2*Real.sqrt radius) := by
    unfold c
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3/2 : ℝ) < -1) hR]
    have hE : (-3/2 : ℝ)+1= -(1/2) := by norm_num
    rw [hE,Real.rpow_neg hR.le,← Real.sqrt_eq_rpow]
    have hp := Real.sqrt_pos.2 hR
    have he := Real.sq_sqrt hR.le
    field_simp
    nlinarith
  have hS : Real.sqrt radius ≤ 320000 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt hR.le]
    norm_num [radius]
  have hz : positiveEnvelope = fun x => a x+b x+c x := rfl
  rw [hz,integral_add (f:=fun x => a x+b x) (ha.add hb) hc,integral_add ha hb,haI]
  linarith

theorem gaussianEnvelope_integrable_and_mass :
    Integrable gaussianEnvelope ∧ (∫ x, gaussianEnvelope x) ≤ (2*Real.pi)*(5*10^6) := by
  obtain ⟨hI,hU⟩ := integral_positiveEnvelope
  have hP : IntegrableOn gaussianEnvelope (Ioi (0 : ℝ)) :=
    hI.integrableOn.congr_fun (fun x hx => by unfold gaussianEnvelope; rw [abs_of_pos (show 0<x from hx)])
      measurableSet_Ioi
  have hM := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hs : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  have hN : IntegrableOn gaussianEnvelope (Iic (0 : ℝ)) := by
    have h := (hM.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (f := gaussianEnvelope) (s := Ioi 0)).2 hP
    rw [hs,show gaussianEnvelope ∘ Neg.neg = gaussianEnvelope from funext gaussianEnvelope_even] at h
    unfold IntegrableOn at *
    rwa [← Measure.restrict_congr_set Iio_ae_eq_Iic]
  have hg : Integrable gaussianEnvelope :=
    integrableOn_univ.mp (by simpa only [Ioi_union_Iic] using hP.union hN)
  have hNI : (∫ x in Iic (0 : ℝ), gaussianEnvelope x) = ∫ x in Ioi (0 : ℝ), gaussianEnvelope x := by
    have h := hM.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding gaussianEnvelope (Ioi 0)
    rw [hs,Measure.restrict_congr_set Iio_ae_eq_Iic] at h
    simpa only [show ∀ x, gaussianEnvelope (-x)=gaussianEnvelope x from gaussianEnvelope_even] using h
  have hp : (∫ x in Ioi (0 : ℝ), gaussianEnvelope x) ≤ 15*10^6 := by
    have he : (∫ x in Ioi (0 : ℝ), gaussianEnvelope x) = ∫ x in Ioi (0 : ℝ), positiveEnvelope x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      unfold gaussianEnvelope
      rw [abs_of_pos (show 0<x from hx)]
    rw [he]
    exact (setIntegral_le_integral hI (Filter.Eventually.of_forall positiveEnvelope_nonneg)).trans hU
  refine ⟨hg,?_⟩
  rw [← integral_add_compl measurableSet_Ioi hg,compl_Ioi,hNI]
  linarith [Real.pi_gt_three]

theorem gaussianEnvelope_atTop : Tendsto gaussianEnvelope atTop (𝓝 0) := by
  have hf := (tendsto_rpow_neg_atTop (y := (3/2 : ℝ)) (by norm_num)).const_mul ((44/5)*radius)
  have hF : Tendsto (fun x : ℝ => (44/5)*radius*x^(-3/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,show -(3/2 : ℝ) = -3/2 by ring] using hf
  apply hF.congr'
  filter_upwards [eventually_gt_atTop radius] with x hx
  have h8 : 8 < x := lt_trans (by norm_num [radius]) hx
  have h0 : 0 ≤ x := by linarith
  have hcc : x ∉ Icc (0 : ℝ) 8 := fun h => (not_le_of_gt h8) h.2
  have hco : x ∉ Ioc (8 : ℝ) radius := fun h => (not_le_of_gt hx) h.2
  simp [gaussianEnvelope,positiveEnvelope,abs_of_nonneg h0,indicator_of_notMem hcc,
    indicator_of_notMem hco,indicator_of_mem (show x∈Ioi radius from hx)]

private theorem negative_half_pow {x : ℝ} (hx : 0 < x) :
    x^(-1/2 : ℝ) = 1/Real.sqrt x := by
  rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,one_div]

private theorem negative_three_halves {x : ℝ} (hx : 0 < x) :
    x^(-3/2 : ℝ) = 1/(x*Real.sqrt x) := by
  rw [show (-3/2:ℝ)= -(1+1/2) by ring,Real.rpow_neg hx.le,Real.rpow_add hx,
    Real.rpow_one,← Real.sqrt_eq_rpow,one_div]

theorem smoothSymbol_envelope (g : ℂ → ℂ) {z : ℂ} (hz : |z.im| ≤ 1/2)
    (hb : ‖g z‖ ≤ 1200)
    (ht : 8 ≤ |z.re| → ‖g z‖ ≤ 8/Real.sqrt |z.re|) :
    ‖smoothSymbol g z‖ ≤ gaussianEnvelope z.re := by
  let x := |z.re|
  have h0 : 0 ≤ x := abs_nonneg _
  have hE : Real.exp (-(1/10^22:ℝ)*z.re^2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z.re])
  have hB := (smooth_strip_amplitude hz).trans (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤11/10))
  unfold smoothSymbol gaussianEnvelope
  change ‖Complex.exp ((-(1/10^22 : ℝ) : ℂ)*z^2)*g z‖ ≤ positiveEnvelope x
  rw [norm_mul]
  by_cases hx : x ≤ 8
  · have h1 : x ∈ Icc (0 : ℝ) 8 := ⟨h0,hx⟩
    have h2 : x ∉ Ioc (8 : ℝ) radius := fun h => (not_lt_of_ge hx) h.1
    have h3 : x ∉ Ioi radius := by
      intro h
      exact (not_lt_of_ge hx) ((by norm_num [radius] : (8 : ℝ)<radius).trans h)
    simp only [positiveEnvelope,indicator_of_mem h1,indicator_of_notMem h2,
      indicator_of_notMem h3,add_zero]
    exact (mul_le_mul hB hb (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · have h8 : 8 < x := lt_of_not_ge hx
    have hpos : 0 < x := by linarith
    have h1 : x ∉ Icc (0 : ℝ) 8 := fun h => hx h.2
    by_cases hr : x ≤ radius
    · have h2 : x ∈ Ioc (8 : ℝ) radius := ⟨h8,hr⟩
      have h3 : x ∉ Ioi radius := fun h => (not_lt_of_ge hr) h
      simp only [positiveEnvelope,indicator_of_notMem h1,indicator_of_mem h2,
        indicator_of_notMem h3,zero_add,add_zero]
      rw [negative_half_pow hpos]
      exact (mul_le_mul hB (ht h8.le) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    · have h2 : x ∉ Ioc (8 : ℝ) radius := fun h => hr h.2
      have h3 : x ∈ Ioi radius := lt_of_not_ge hr
      simp only [positiveEnvelope,indicator_of_notMem h1,indicator_of_notMem h2,
        indicator_of_mem h3,zero_add]
      rw [negative_three_halves hpos]
      have he : Real.exp (-(1/10^22:ℝ)*z.re^2) ≤ radius/x := by
        rw [show z.re^2 = x^2 from (sq_abs z.re).symm,
          show -(1/10^22:ℝ)*x^2 = -((1/10^22:ℝ)*x^2) by ring, Real.exp_neg,← one_div]
        have hr₀ : 0 < radius := by norm_num [radius]
        rw [show radius/x = 1/(x/radius) by field_simp]
        apply one_div_le_one_div_of_le (div_pos hpos hr₀)
        have hR := Real.add_one_le_exp ((1/10^22:ℝ)*x^2)
        have hxx : (1/10^22:ℝ)*x^2 ≥ x/radius := by
          have h' := mul_nonneg hpos.le (sub_nonneg.2 (mem_Ioi.1 h3).le)
          unfold radius at h' ⊢
          nlinarith
        linarith
      have hG := (smooth_strip_amplitude hz).trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hc : 0 ≤ (11/10 : ℝ)*(radius/x) := by unfold radius; positivity
      exact (mul_le_mul hG (ht h8.le) (norm_nonneg _) hc).trans_eq (by ring)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
