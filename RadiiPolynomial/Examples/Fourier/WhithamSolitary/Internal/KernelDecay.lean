import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Horizontal
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.StripFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The spectral multiplier carries angular frequency, while the Fourier
transform integrates in ordinary frequency. -/
def inverseKernel (g : ℂ → ℂ) (t : ℝ) : ℂ :=
  𝓕⁻ (fun ξ : ℝ => g (((2*Real.pi*ξ : ℝ) : ℂ))) t

theorem kernel_of_uniform_envelope {a C : ℝ} (ha : 0 ≤ a)
    (g : ℂ → ℂ) (hg : ∀ z : ℂ, |z.im| ≤ a → AnalyticAt ℂ g z)
    (heven : Function.Even (fun x : ℝ => g x))
    (b : ℝ → ℝ) (hb : Integrable b)
    (hb' : ∫ u, b u ≤ (2*Real.pi)*C)
    (hbE : Function.Even b) (hb₀ : Tendsto b atTop (𝓝 0))
    (hbound : ∀ z : ℂ, |z.im| ≤ a → ‖g z‖ ≤ b z.re)
    (t : ℝ) :
    ‖inverseKernel g t‖ ≤ C * Real.exp (-a * |t|) := by
  let s := 2*Real.pi
  have hs : 0 < s := by dsimp [s]; positivity
  let A := a/s
  have hA : 0 ≤ A := div_nonneg ha hs.le
  have hscale : s*A = a := by change s*(a/s)=a; field_simp
  let G : ℂ → ℂ := fun z => g ((s : ℂ)*z)
  have hG (z : ℂ) (hz : |z.im| ≤ A) : AnalyticAt ℂ G z := by
    apply AnalyticAt.comp (f := fun w : ℂ => (s : ℂ)*w) ?_ (by fun_prop)
    apply hg
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hz hs.le).trans_eq (hscale)
  have hc (y : ℝ) (hy : |y| ≤ A) : Continuous (fun x : ℝ => G (x+y*Complex.I)) := by
    apply continuous_iff_continuousAt.2
    intro x
    have hy' : |((x : ℂ)+y*Complex.I).im| ≤ A := by
      simpa [Complex.add_im, Complex.mul_im] using hy
    have hC : Continuous (fun x : ℝ => (x : ℂ)+y*Complex.I) := by fun_prop
    let j : ℝ → ℂ := fun w => (w:ℂ)+y*Complex.I
    have hj : ContinuousAt j x := hC.continuousAt
    have hh : ContinuousAt G (j x) := (hG _ hy').continuousAt
    change ContinuousAt (G ∘ j) x
    exact hh.comp hj
  have hm (y : ℝ) (hy : |y| ≤ A) (x : ℝ) : ‖G (x+y*Complex.I)‖ ≤ b (s*x) := by
    have hIm : (((s : ℂ)*((x : ℂ)+y*Complex.I)) : ℂ).im = s*y := by
      simp [Complex.mul_im, Complex.add_im]
    have hRe : (((s : ℂ)*((x : ℂ)+y*Complex.I)) : ℂ).re = s*x := by
      simp [Complex.mul_re, Complex.add_re]
    have h := hbound ((s : ℂ)*((x : ℂ)+y*Complex.I)) (by
      rw [hIm, abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left hy hs.le).trans_eq hscale)
    rwa [hRe] at h
  have hI := hb.comp_mul_left' hs.ne'
  have hGI (y : ℝ) (hy : |y| ≤ A) :
      Integrable (fun x : ℝ => G (x+y*Complex.I)) :=
    hI.mono' (hc y hy).aestronglyMeasurable (.of_forall (hm y hy))
  have hInt (y : ℝ) (hy : |y| ≤ A) :
      (∫ x : ℝ, ‖G (x+y*Complex.I)‖) ≤ C := by
    refine (integral_mono (hGI y hy).norm hI (hm y hy)).trans ?_
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hs), smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hb' (inv_nonneg.2 hs.le)).trans_eq (by change s⁻¹*(s*C) = C; field_simp)
  have hGdiff : DifferentiableOn ℂ G {z : ℂ | z.im ∈ Icc (0 : ℝ) A} := by
    intro z hz
    change 0 ≤ z.im ∧ z.im ≤ A at hz
    exact (hG z (by rw [abs_of_nonneg hz.1]; exact hz.2)).differentiableAt.differentiableWithinAt
  have h0 : Integrable (fun x : ℝ => G x) := by simpa using hGI 0 (by simpa using hA)
  have hV : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) A,
      ‖G (R+y*Complex.I)‖ ≤ b (s*R) ∧ ‖G (-R+y*Complex.I)‖ ≤ b (s*R) := by
    apply Filter.Eventually.of_forall
    intro R y hy
    have hy' : |y| ≤ A := by rw [abs_of_nonneg hy.1]; exact hy.2
    have hn := hm y hy' (-R)
    rw [mul_neg, hbE] at hn
    exact ⟨hm y hy' R, by simpa only [Complex.ofReal_neg] using hn⟩
  have hb₁ : Tendsto (fun R : ℝ => b (s*R)) atTop (𝓝 0) :=
    hb₀.comp (tendsto_id.const_mul_atTop hs)
  have hpos (x : ℝ) (hx : 0 ≤ x) : ‖inverseKernel g x‖ ≤ C*Real.exp (-a*x) := by
    have hu := inverse_fourier_strip_bound hA hx G hGdiff h0 (hGI A (by rw [abs_of_nonneg hA]))
      (fun R => b (s*R)) hb₁ hV
    have he : -2*Real.pi*x*A = -a*x := by
      rw [show -2*Real.pi*x*A = -(s*A)*x by dsimp [s]; ring, hscale]
    have hf : (fun ξ : ℝ => G ξ) = (fun ξ : ℝ => g (((2*Real.pi*ξ : ℝ) : ℂ))) := by
      funext ξ
      simp [G, s, Complex.ofReal_mul]
    rw [he,hf] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (hInt A (by rw [abs_of_nonneg hA])) (Real.exp_nonneg _)).trans_eq (mul_comm _ _))
  have hEven : Function.Even (inverseKernel g) := by
    intro x
    let f := fun ξ : ℝ => g (((s*ξ : ℝ) : ℂ))
    have hF : (fun ξ => f (-ξ)) = f := funext fun ξ => by simpa [f, mul_neg] using heven (s*ξ)
    change 𝓕⁻ f (-x) = 𝓕⁻ f x
    calc
      _ = 𝓕 f x := by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
      _ = _ := by rw [Real.fourierInv_eq_fourier_comp_neg, hF]
  rcases le_or_gt 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using hpos t ht
  · simpa only [hEven t, abs_of_nonpos ht.le] using hpos (-t) (by linarith)

theorem residual_even (m : GraphModel) (hm : 0 ≤ m.surfaceTension) :
    Function.Even (fun x : ℝ => residualStripSymbol m x) := by
  intro x
  change dispersionRoot m.surfaceTension ((-x : ℝ):ℂ) /
    (1+(m.lift : ℂ)*((-x : ℝ):ℂ)^2) = dispersionRoot m.surfaceTension (x:ℂ) /
    (1+(m.lift : ℂ)*(x:ℂ)^2)
  rw [dispersionRoot_ofReal hm, dispersionRoot_ofReal hm, whithamSymbol_neg, Complex.ofReal_neg, neg_sq]

private theorem zeroth_even (m : GraphModel) (hm : 0 ≤ m.surfaceTension) :
    Function.Even (fun x : ℝ => zerothStripSymbol m x) := by
  intro x
  change ((dispersionRoot m.surfaceTension ((-x : ℝ):ℂ)-(m.speed:ℂ)) *
    (1+(m.lift : ℂ)*((-x : ℝ):ℂ)^2))⁻¹ = ((dispersionRoot m.surfaceTension (x:ℂ)-(m.speed:ℂ)) *
    (1+(m.lift : ℂ)*(x:ℂ)^2))⁻¹
  rw [dispersionRoot_ofReal hm, dispersionRoot_ofReal hm, whithamSymbol_neg, Complex.ofReal_neg, neg_sq]

def reciprocalEnvelope (D x : ℝ) := D * (1+x^2)⁻¹

theorem reciprocal_integrable (D : ℝ) : Integrable (reciprocalEnvelope D) :=
  integrable_inv_one_add_sq.const_mul D

private theorem reciprocal_integral (D : ℝ) :
    ∫ x, reciprocalEnvelope D x = D*Real.pi := by
  simp [reciprocalEnvelope, integral_const_mul]

private theorem tendsto_reciprocal (D : ℝ) : Tendsto (reciprocalEnvelope D) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 1+x^2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
  change Tendsto (fun x => D*(1+x^2)⁻¹) atTop (𝓝 0)
  have h₂ : Tendsto (fun x : ℝ => (1+x^2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp h₁
  simpa only [mul_zero] using h₂.const_mul D

theorem gravity_residual_kernel_decay (t : ℝ) :
    ‖inverseKernel (residualStripSymbol gravityModel) t‖ ≤ 4*Real.exp (-(1/2)*|t|) := by
  apply kernel_of_uniform_envelope (by norm_num) _ (fun _ h => gravity_residualStripSymbol_analytic h)
    (residual_even _ (by norm_num [gravityModel])) (reciprocalEnvelope 8) (reciprocal_integrable 8)
  · rw [reciprocal_integral]; ring_nf; rfl
  · intro x; simp [reciprocalEnvelope]
  · exact tendsto_reciprocal 8
  · intro z hz; simpa [reciprocalEnvelope, div_eq_mul_inv] using gravity_residual_symbol_norm hz

theorem gravity_zeroth_kernel_decay (t : ℝ) :
    ‖inverseKernel (zerothStripSymbol gravityModel) t‖ ≤ (200/3)*Real.exp (-(1/2)*|t|) := by
  apply kernel_of_uniform_envelope (by norm_num) _ (fun _ h => (gravity_localizationSymbols_analytic h).1)
    (zeroth_even _ (by norm_num [gravityModel])) (reciprocalEnvelope (400/3)) (reciprocal_integrable _)
  · rw [reciprocal_integral]; ring_nf; rfl
  · intro x; simp [reciprocalEnvelope]
  · exact tendsto_reciprocal _
  · intro z hz; simpa [reciprocalEnvelope, div_eq_mul_inv] using gravity_zeroth_symbol_norm hz

theorem capillary_zeroth_kernel_decay (t : ℝ) :
    ‖inverseKernel (zerothStripSymbol capillaryModel) t‖ ≤ (40/3)*Real.exp (-(1/4)*|t|) := by
  apply kernel_of_uniform_envelope (by norm_num) _ (fun _ h => (capillary_localizationSymbols_analytic h).1)
    (zeroth_even _ (by norm_num [capillaryModel])) (reciprocalEnvelope (80/3)) (reciprocal_integrable _)
  · rw [reciprocal_integral]; ring_nf; rfl
  · intro x; simp [reciprocalEnvelope]
  · exact tendsto_reciprocal _
  · intro z hz; simpa [reciprocalEnvelope, div_eq_mul_inv] using capillary_zeroth_symbol_norm hz

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
