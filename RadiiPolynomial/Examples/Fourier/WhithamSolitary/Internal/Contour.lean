import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Rectangular contour transport for the integrable Whitham localization
kernels. The short-distance singular kernel has a different proof. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Interval Topology

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

/-- A holomorphic strip function has equal horizontal integrals once its
two vertical edge norms tend to zero. The function can already include
the exponential Fourier factor. -/
theorem strip_integral {a : ℝ} (ha : 0 ≤ a) (f : ℂ → ℂ)
    (hA : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Icc (0 : ℝ) a})
    (h0 : Integrable (fun x : ℝ => f x))
    (h1 : Integrable (fun x : ℝ => f (x + a * Complex.I)))
    (b : ℝ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hside : ∀ᶠ R : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) a,
      ‖f (R+y*Complex.I)‖ ≤ b R ∧ ‖f (-R+y*Complex.I)‖ ≤ b R) :
    (∫ x : ℝ, f x) = ∫ x : ℝ, f (x+a*Complex.I) := by
  have hC (R : ℝ) :
      (∫ x in -R..R, f (x : ℂ)) - (∫ x in -R..R, f (x+a*Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..a, f (R+y*Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..a, f (-R+y*Complex.I)) = 0 := by
    have hSub : ([[(Complex.mk (-R) 0).re,(Complex.mk R a).re]] ×ℂ
        [[(Complex.mk (-R) 0).im,(Complex.mk R a).im]]) ⊆ {z : ℂ | z.im ∈ Icc (0 : ℝ) a} := by
      intro z hz
      have hz' := hz.2
      change z.im ∈ [[(0 : ℝ),a]] at hz'
      rwa [uIcc_of_le ha] at hz'
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (Complex.mk (-R) 0) (Complex.mk R a) (hA.mono hSub)
    simpa only [Complex.ofReal_neg, Complex.ofReal_zero,
      zero_mul, add_zero, smul_eq_mul] using h
  have hT (rev : Bool) : Tendsto
      (fun R : ℝ => ∫ y in (0 : ℝ)..a, f (((if rev then -R else R) : ℝ) + y*Complex.I))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by
      simpa only [mul_zero] using Tendsto.const_mul a hb)
    filter_upwards [hside] with R hR
    have he : ∀ y ∈ Ι (0 : ℝ) a,
        ‖f (((if rev then -R else R) : ℝ) + y*Complex.I)‖ ≤ b R := by
      intro y hy
      rw [uIoc_of_le ha] at hy
      cases rev
      · exact (hR y (Ioc_subset_Icc_self hy)).1
      · simpa using (hR y (Ioc_subset_Icc_self hy)).2
    have hv := intervalIntegral.norm_integral_le_of_norm_le_const he
    rw [sub_zero, abs_of_nonneg ha, mul_comm] at hv
    exact hv
  have hI := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hJ := intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hV₁ := (tendsto_const_nhds (x := Complex.I)).mul (hT false)
  have hV₂ := (tendsto_const_nhds (x := Complex.I)).mul (hT true)
  have h := ((hI.sub hJ).add hV₁).sub hV₂
  have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 (((∫ x : ℝ, f x) - (∫ x : ℝ, f (x+a*Complex.I))) + Complex.I*0 - Complex.I*0)) := by
    apply h.congr' (.of_forall ?_)
    intro R
    simpa using hC R
  have huv := tendsto_nhds_unique tendsto_const_nhds hz
  exact sub_eq_zero.1 (by simpa only [mul_zero, add_zero, sub_zero] using huv.symm)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
