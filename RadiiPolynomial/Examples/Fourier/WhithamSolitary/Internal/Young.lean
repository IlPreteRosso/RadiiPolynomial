import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The real-line (L^1 * L^2 \to L^2) estimate, with constant one. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped Convolution ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

abbrev conv (f g : ℝ → ℂ) : ℝ → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g

lemma lpNorm_two (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume) :
    lpNorm f 2 volume = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two, one_div]

private lemma weighted_cs (f g : ℝ → ℂ) (hf : Integrable f)
    (hg : AEStronglyMeasurable g volume) (x : ℝ)
    (hk : Integrable (fun y => ‖f y‖ * ‖g (x-y)‖ ^ 2)) :
    ‖conv f g x‖ ^ 2 ≤ (∫ y, ‖f y‖) * (∫ y, ‖f y‖ * ‖g (x-y)‖ ^ 2) := by
  let a := fun y => Real.sqrt ‖f y‖
  let b := fun y => a y * ‖g (x-y)‖
  have ha0 (y : ℝ) : 0 ≤ a y := Real.sqrt_nonneg _
  have hb0 (y : ℝ) : 0 ≤ b y := mul_nonneg (ha0 _) (norm_nonneg _)
  have ha2 (y : ℝ) : a y ^ 2 = ‖f y‖ := Real.sq_sqrt (norm_nonneg _)
  have hb2 (y : ℝ) : b y ^ 2 = ‖f y‖ * ‖g (x-y)‖ ^ 2 := by
    dsimp only [b]
    rw [mul_pow, ha2]
  have haM : AEStronglyMeasurable a volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
  have hbM : AEStronglyMeasurable b volume :=
    haM.mul (hg.comp_measurePreserving (volume.measurePreserving_sub_left x)).norm
  have ha : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq haM).2 (by simpa only [ha2] using hf.norm)
  have hb : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq hbM).2 (by simpa only [hb2] using hk)
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hCS := integral_mul_norm_le_Lp_mul_Lq hp (by simpa using ha) (by simpa using hb)
  simp_rw [Real.norm_of_nonneg (ha0 _), Real.norm_of_nonneg (hb0 _), Real.rpow_two, ha2, hb2,
    ← Real.sqrt_eq_rpow] at hCS
  have huv (y : ℝ) : a y * b y = ‖f y * g (x-y)‖ := by
    dsimp only [b]
    rw [norm_mul, ← mul_assoc, ← pow_two, ha2]
  have hconv : ‖conv f g x‖ ≤
      Real.sqrt (∫ y, ‖f y‖) * Real.sqrt (∫ y, ‖f y‖ * ‖g (x-y)‖ ^ 2) := by
    have h := norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) (fun y => f y * g (x-y))
    simp only [huv] at hCS
    exact h.trans hCS
  have h := pow_le_pow_left₀ (norm_nonneg _) hconv 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => norm_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => by positivity)] at h
  exact h

/-- Continuous convolution from an L¹ input and an L² input into L² with sharp constant one. -/
theorem young (f g : ℝ → ℂ) (hf : Integrable f) (hg : MemLp g 2 volume) :
    MemLp (conv f g) 2 volume ∧ lpNorm (conv f g) 2 volume ≤ lpNorm f 1 volume * lpNorm g 2 volume := by
  let k := fun x y : ℝ => ‖f y‖ * ‖g (x-y)‖ ^ 2
  let F := ∫ y, ‖f y‖
  let G := ∫ y, ‖g y‖ ^ 2
  have hG : Integrable (fun y => ‖g y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hprod : Integrable (Function.uncurry k) (volume.prod volume) :=
    hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hG
  have hmajor : Integrable (fun x => F * ∫ y, k x y) :=
    hprod.integral_prod_left.const_mul F
  have hmeas := hf.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℂ ℂ) hg.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂volume, ‖conv f g x‖ ^ 2 ≤ F * ∫ y, k x y := by
    filter_upwards [hprod.prod_right_ae] with x hx
    exact weighted_cs f g hf hg.aestronglyMeasurable x hx
  have hInt : Integrable (fun x => ‖conv f g x‖ ^ 2) := by
    apply hmajor.mono' (hmeas.norm.pow 2)
    filter_upwards [hdom] with x hx
    change ‖‖conv f g x‖ ^ 2‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 hInt, ?_⟩
  have hMass : ∫ x, ∫ y, k x y = F*G := by
    rw [integral_integral_swap hprod]
    simp only [k, integral_const_mul]
    have hshift (y : ℝ) : (∫ x, ‖g (x-y)‖ ^ 2) = G :=
      integral_sub_right_eq_self (fun x => ‖g x‖ ^ 2) y
    simp_rw [hshift]
    exact integral_mul_const G _
  have hNorm := integral_mono_ae hInt hmajor hdom
  rw [integral_const_mul, hMass] at hNorm
  rw [lpNorm_two _ hmeas, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable,
    lpNorm_two _ hg.aestronglyMeasurable]
  change Real.sqrt _ ≤ F * Real.sqrt G
  rw [Real.sqrt_le_left (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact hNorm.trans_eq (by ring)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
