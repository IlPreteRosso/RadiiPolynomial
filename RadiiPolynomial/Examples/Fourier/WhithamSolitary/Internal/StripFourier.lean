import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Contour
import Mathlib.Analysis.Fourier.FourierTransform

noncomputable section
open MeasureTheory Filter Set Complex
open scoped FourierTransform RealInnerProductSpace Topology

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

private def expFrequency (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I * z)

private theorem expFrequency_norm (t x y : ℝ) :
    ‖expFrequency t ((x : ℂ)+y*Complex.I)‖ = Real.exp (-2*Real.pi*t*y) := by
  unfold expFrequency
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private theorem expFrequency_norm_real (t x : ℝ) : ‖expFrequency t (x : ℂ)‖ = 1 := by
  have h := expFrequency_norm t x 0
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Real.exp_zero] using h

/-- An integrable Fourier symbol holomorphic on an upper strip gives a
one-sided exponential estimate for the actual inverse transform.
The norm of the shifted horizontal symbol is the remaining input. -/
theorem inverse_fourier_strip_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (g : ℂ → ℂ)
    (hA : DifferentiableOn ℂ g {z : ℂ | z.im ∈ Icc (0 : ℝ) a})
    (h0 : Integrable (fun ξ : ℝ => g ξ))
    (h1 : Integrable (fun ξ : ℝ => g (ξ+a*Complex.I)))
    (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hside : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) a,
      ‖g (R+y*Complex.I)‖ ≤ b R ∧ ‖g (-R+y*Complex.I)‖ ≤ b R) :
    ‖𝓕⁻ (fun ξ : ℝ => g ξ) t‖ ≤
      Real.exp (-2*Real.pi*t*a) * ∫ ξ : ℝ, ‖g (ξ+a*Complex.I)‖ := by
  let F := fun z => expFrequency t z * g z
  have hD : Differentiable ℂ (expFrequency t) := by
    unfold expFrequency
    fun_prop
  have hFA : DifferentiableOn ℂ F {z : ℂ | z.im ∈ Icc (0 : ℝ) a} :=
    hD.differentiableOn.mul hA
  have hE (x y : ℝ) (hy : 0 ≤ y) : ‖expFrequency t ((x : ℂ)+y*Complex.I)‖ ≤ 1 := by
    rw [expFrequency_norm]
    apply Real.exp_le_one_iff.2
    have hn : 0 ≤ 2*Real.pi*t*y := by positivity
    linarith
  have hF0 : Integrable (fun ξ : ℝ => F ξ) := by
    exact h0.bdd_mul (c := 1) ((hD.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable)
      (.of_forall fun x => (expFrequency_norm_real t x).le)
  have hF1 : Integrable (fun ξ : ℝ => F (ξ+a*Complex.I)) := by
    exact h1.bdd_mul (c := 1) ((hD.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun x => hE x a ha)
  have hevent : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) a,
      ‖F (R+y*Complex.I)‖ ≤ b R ∧ ‖F (-R+y*Complex.I)‖ ≤ b R := by
    filter_upwards [hside] with R hR y hy
    have hbnd (x : ℝ) :
        ‖F ((x : ℂ)+y*Complex.I)‖ ≤ ‖g (x+y*Complex.I)‖ := by
      change ‖expFrequency t ((x : ℂ)+y*Complex.I) * g (x+y*Complex.I)‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hE x y hy.1) (norm_nonneg _)).trans_eq (one_mul _)
    have hneg : ‖F (-R+y*Complex.I)‖ ≤ ‖g (-R+y*Complex.I)‖ := by
      simpa only [Complex.ofReal_neg] using (hbnd (-R))
    exact ⟨(hbnd R).trans (hR y hy).1, hneg.trans (hR y hy).2⟩
  have hshift := strip_integral ha F hFA hF0 hF1 b hb hevent
  have hreturn : 𝓕⁻ (fun ξ : ℝ => g ξ) t = ∫ ξ : ℝ, F ξ := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    change Complex.exp _ • g ξ = expFrequency t ξ * g ξ
    rw [smul_eq_mul]
    congr 2
    simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hreturn, hshift]
  apply (norm_integral_le_integral_norm _).trans
  simp only [F, norm_mul, expFrequency_norm, integral_const_mul, le_refl]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
