import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SpatialTail
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

theorem exp_abs_integrals {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a*|x|)) ∧
    (∫ x : ℝ, Real.exp (-a*|x|)) = 2/a := by
  let f := fun x : ℝ => Real.exp (-a*|x|)
  have hEven (x : ℝ) : f (-x) = f x := by simp [f]
  have hfPos : IntegrableOn f (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).congr_fun
      (fun x hx => by unfold f; rw [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  have hM := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hs : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  have hfNeg : IntegrableOn f (Iic (0 : ℝ)) := by
    have h := (hM.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (f := f) (s := Ioi 0)).2 hfPos
    rw [hs, show f ∘ Neg.neg = f from funext hEven] at h
    unfold IntegrableOn at *
    rwa [← Measure.restrict_congr_set Iio_ae_eq_Iic]
  have hf : Integrable f := integrableOn_univ.mp (by simpa only [Ioi_union_Iic] using hfPos.union hfNeg)
  have hpos : (∫ x in Ioi (0 : ℝ), f x) = a⁻¹ := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), Real.exp (-a*x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        unfold f
        rw [abs_of_pos (show 0 < x from hx)]
      _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.2 ha)]; simp
  have hneg : (∫ x in Iic (0 : ℝ), f x) = a⁻¹ := by
    have h := hM.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Ioi 0)
    rw [hs, Measure.restrict_congr_set Iio_ae_eq_Iic, hpos] at h
    simpa only [hEven] using h
  refine ⟨hf,?_⟩
  change (∫ x, f x) = 2/a
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hf, compl_Ioi, hpos, hneg]
  ring

private theorem shift_exp_abs (a c : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a*|x+c|)) ∧
    (∫ x : ℝ, Real.exp (-a*|x+c|)) = 2/a := by
  have h := measurePreserving_add_right (volume : Measure ℝ) c
  have hh := exp_abs_integrals ha
  exact ⟨h.integrable_comp_of_integrable hh.1,
    (h.integral_comp (Homeomorph.addRight c).measurableEmbedding _).trans hh.2⟩

/-- Squared localization norm. The overlap of the exponentials over the
two ends is exponentially small, so the estimate retains two edge masses. -/
theorem periodError_norm_sq {a d Q : ℝ} (ha : 0 < a) (hd : 0 < d) (hQ : 0 ≤ Q)
    (hexp : Real.exp (-a*d) ≤ 1/1000)
    (S : ℝ → ℂ) (hS : Measurable S)
    (hR : ∀ x, d ≤ x → ‖S x‖ ≤ Q*Real.exp (-a*(x-d)))
    (hL : ∀ x, x ≤ -d → ‖S x‖ ≤ Q*Real.exp (-a*(-d-x))) :
    MemLp (periodError d S) 2 volume ∧
      (∫ x, ‖periodError d S x‖^2) ≤ (101/100)*(2/a)*Q^2 := by
  let e := Real.exp (-a*d)
  let q := Real.exp (-a*(2*d))
  let H := Q/(1-q)
  let u := fun x : ℝ => Real.exp (-a*|x+d|)
  let v := fun x : ℝ => Real.exp (-a*|x-d|)
  have he : 0 ≤ e := Real.exp_nonneg _
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq : q ≤ 1/1000 := by
    apply le_trans (b := e) _ hexp
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg ha.le hd.le]
  have hqpos : 0 < 1-q := by linarith
  have hm : AEStronglyMeasurable (periodError d S) volume := by
    apply Measurable.aestronglyMeasurable
    unfold periodError
    apply hS.sub
    apply Measurable.indicator _ measurableSet_Ioo
    unfold periodize
    exact Measurable.tsum fun j => hS.comp (by fun_prop)
  have hdom (x : ℝ) : ‖periodError d S x‖ ≤ H*(u x+v x) :=
    periodError_pointwise hd hQ (hq.trans (by norm_num)) S hR hL x
  have hf (c : ℝ) : Integrable (fun x : ℝ => (Real.exp (-a*|x+c|))^2) ∧
      (∫ x : ℝ, (Real.exp (-a*|x+c|))^2) = a⁻¹ := by
    have hh := shift_exp_abs (2*a) c (by positivity)
    have h' : (fun x : ℝ => (Real.exp (-a*|x+c|))^2) =
        fun x => Real.exp (-(2*a)*|x+c|) := by
      funext x
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [h']
    exact ⟨hh.1, hh.2.trans (by field_simp)⟩
  have hUV (x : ℝ) : u x*v x ≤ e*Real.exp (-a*|x|) := by
    have h₁ : 2*d ≤ |x+d|+|x-d| := by
      have hh := abs_sub (x+d) (x-d)
      rwa [show x+d-(x-d)=2*d by ring, abs_of_nonneg (by positivity)] at hh
    have h₂ : 2*|x| ≤ |x+d|+|x-d| := by
      have hh := abs_add_le (x+d) (x-d)
      rwa [show x+d+(x-d)=2*x by ring, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hh
    unfold u v e
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg ha.le (show 0 ≤ |x+d|+|x-d|-d-|x| by linarith)]
  have hUV_I : Integrable (fun x => u x*v x) := by
    apply ((exp_abs_integrals ha).1.const_mul e).mono'
        ((show Continuous (fun x => u x*v x) by unfold u v; fun_prop).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (by unfold u v; positivity)]
    exact hUV x
  have hUV_B : (∫ x, u x*v x) ≤ e*(2/a) := by
    have hs := integral_mono hUV_I ((exp_abs_integrals ha).1.const_mul e) hUV
    rwa [integral_const_mul, (exp_abs_integrals ha).2] at hs
  have hu2 : Integrable (fun x => (u x)^2) := (hf d).1
  have hv2 : Integrable (fun x => (v x)^2) := by simpa only [v,sub_eq_add_neg] using (hf (-d)).1
  have hBound_I : Integrable (fun x => (H*(u x+v x))^2) := by
    have ht := ((hu2.add (hUV_I.const_mul 2)).add hv2).const_mul (H^2)
    apply ht.congr
    apply Filter.Eventually.of_forall
    intro x
    change H^2 * ((u x)^2+2*(u x*v x)+(v x)^2) = _
    ring
  have hI : Integrable (fun x => ‖periodError d S x‖^2) := by
    apply hBound_I.mono' (hm.norm.pow 2)
    apply Filter.Eventually.of_forall
    intro x
    change ‖‖periodError d S x‖^2‖ ≤ (H*(u x+v x))^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdom x) 2
  have hM := integral_mono hI hBound_I (fun x => pow_le_pow_left₀ (norm_nonneg _) (hdom x) 2)
  have hB : (∫ x, (H*(u x+v x))^2) ≤ H^2*(2/a)*(1+2*e) := by
    have hs : (fun x => (H*(u x+v x))^2) = fun x => H^2*((u x)^2+2*(u x*v x)+(v x)^2) := by
      funext x
      ring
    have huv' : Integrable (fun x => (u x)^2+2*(u x*v x)) := hu2.add (hUV_I.const_mul 2)
    rw [hs, integral_const_mul, integral_add huv' hv2, integral_add hu2 (hUV_I.const_mul 2),
      integral_const_mul]
    have hu : (∫ x, (u x)^2) = a⁻¹ := (hf d).2
    rw [hu]
    have hv : (∫ x, (v x)^2) = a⁻¹ := by simpa only [v, sub_eq_add_neg] using (hf (-d)).2
    rw [hv]
    have hle : a⁻¹ + 2*(∫ x, u x*v x) + a⁻¹ ≤ (2/a)*(1+2*e) := by
      have heq : (2/a)*(1+2*e) = a⁻¹+2*(e*(2/a))+a⁻¹ := by ring
      rw [heq]
      linarith [hUV_B]
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg H)).trans_eq (by ring)
  have hc : (1+2*e)/(1-q)^2 ≤ (101/100 : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hqpos)).2
    nlinarith [hexp, hq, sq_nonneg q]
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hI, hM.trans (hB.trans ?_)⟩
  have heq : H^2*(2/a)*(1+2*e) = ((1+2*e)/(1-q)^2)*((2/a)*Q^2) := by
    unfold H
    rw [div_pow]
    ring
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
