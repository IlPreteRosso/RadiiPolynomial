import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GaussianEnvelope
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelDecay

noncomputable section
open MeasureTheory Complex Filter Set
open scoped FourierTransform Topology

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem kernel_of_parity_envelope {a C : ℝ} (ha : 0 ≤ a)
    (g : ℂ → ℂ) (hg : ∀ z : ℂ, |z.im| ≤ a → AnalyticAt ℂ g z)
    (σ : ℂ) (hσ : ‖σ‖=1)
    (hParity : ∀ x : ℝ, g ((-x:ℝ):ℂ)=σ*g (x:ℂ))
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
  have hEven (x : ℝ) : ‖inverseKernel g (-x)‖ = ‖inverseKernel g x‖ := by
    let f := fun ξ : ℝ => g ((s*ξ : ℝ) : ℂ)
    have hF : (fun ξ => f (-ξ)) = fun ξ => σ*f ξ := funext fun ξ => by
      simpa [f,mul_neg] using hParity (s*ξ)
    have hl : 𝓕⁻ f (-x) = 𝓕 f x := by rw [Real.fourierInv_eq_fourier_neg,neg_neg]
    have hr : 𝓕⁻ f x = σ*𝓕 f x := by
      rw [Real.fourierInv_eq_fourier_comp_neg,hF]
      simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      ring
    change ‖𝓕⁻ f (-x)‖ = ‖𝓕⁻ f x‖
    rw [hl,hr,norm_mul,hσ,one_mul]
  rcases le_or_gt 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using hpos t ht
  · simpa only [hEven t, abs_of_nonpos ht.le] using hpos (-t) (by linarith)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
