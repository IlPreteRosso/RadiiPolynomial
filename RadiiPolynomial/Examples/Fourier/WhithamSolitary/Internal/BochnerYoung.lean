import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FourierProduct

/-!
Identification of the Bochner integral of translated (L^2) classes with
the actual pointwise convolution. Test against smooth compact profiles so
no point evaluation on the (L^2) quotient is needed.
-/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal SchwartzMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

private theorem rightMeasurePreserving (t : ℝ) :
    MeasurePreserving (rightTranslate t) volume volume := by
  change MeasurePreserving (fun x : ℝ => x-t) volume volume
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)

private theorem integrable_pair_kernel (f : ℝ → ℂ) (hf : Integrable f)
    (g φ : ComplexL2) :
    Integrable (fun p : ℝ × ℝ => f p.2 * (φ p.1 * g (p.1-p.2))) (volume.prod volume) := by
  have hφ := Lp.memLp φ
  have hg := Lp.memLp g
  have hMeas :
      AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 * (φ p.1 * g (p.1-p.2))) (volume.prod volume) := by
    have h := hf.aestronglyMeasurable.convolution_integrand (mul ℂ ℂ) hg.aestronglyMeasurable
    have hh := h.mul hφ.aestronglyMeasurable.comp_fst
    convert hh using 1
    funext p
    simp only [Pi.mul_apply, mul_apply']
    ring
  refine (integrable_prod_iff' hMeas).2 ⟨?_, ?_⟩
  · filter_upwards with y
    exact (hφ.integrable_mul (hg.comp_measurePreserving (rightMeasurePreserving y))).const_mul _
  · have ht := hMeas.prod_swap.norm.integral_prod_right'
    refine (hf.norm.mul_const (‖φ‖*‖g‖)).mono' ht ?_
    filter_upwards with y
    let gY := fun x : ℝ => g (x-y)
    have hY : MemLp gY 2 volume := hg.comp_measurePreserving (rightMeasurePreserving y)
    have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hCS := integral_mul_norm_le_Lp_mul_Lq hp (by simpa using hφ) (by simpa using hY)
    have hN : lpNorm gY 2 volume = ‖g‖ := by
      rw [← toReal_eLpNorm, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
        (rightMeasurePreserving y))
    have hBound : (∫ x, ‖φ x‖*‖gY x‖) ≤ ‖φ‖*‖g‖ := by
      rw [← hN, show ‖φ‖ = lpNorm (φ : ℝ → ℂ) 2 volume from rfl,
        lpNorm_two _ hφ.aestronglyMeasurable, lpNorm_two _ hY.aestronglyMeasurable]
      simpa [Real.rpow_two, Real.sqrt_eq_rpow] using hCS
    change ‖∫ x, ‖f y * (φ x * gY x)‖‖ ≤ ‖f y‖ * (‖φ‖*‖g‖)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBound (norm_nonneg _)

/-- The quotient-valued translation integral and the spectrally evaluated
convolution give the same (L^2) class. -/
theorem translationIntegral_eq_toLp (f : ℝ → ℂ) (hf : Integrable f) (g : ComplexL2) :
    (∫ y, f y • translateL2 g y) =
      (young f (g : ℝ → ℂ) hf (Lp.memLp g)).1.toLp (conv f g) := by
  let H : ComplexL2 := ∫ y, f y • translateL2 g y
  let hconv := (young f (g : ℝ → ℂ) hf (Lp.memLp g)).1
  let C : ComplexL2 := hconv.toLp (conv f g)
  have hI := (translationIntegral_le f hf g).1
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp H).locallyIntegrable (by norm_num))
    ((Lp.memLp C).locallyIntegrable (by norm_num))
  intro ψ hψ hψc
  have hC₁ : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
  have hC₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ ψ) :=
    Complex.ofRealCLM.contDiff.comp hψ
  let test : 𝓢(ℝ, ℂ) := hC₁.toSchwartzMap hC₂
  let φ : ComplexL2 := test.toLp 2
  let P : ComplexL2 →L[ℂ] ℂ := (mul ℂ ℂ).lpPairing volume 2 2 φ
  have hφ : (φ : ℝ → ℂ) =ᵐ[volume] fun x => (ψ x : ℂ) := test.coeFn_toLp two_ne_zero volume
  have hPair (u : ComplexL2) : P u = ∫ x, φ x * u x :=
    lpPairing_eq_integral (mul ℂ ℂ) φ u
  calc
    _ = P H := by
      rw [hPair]
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      rw [hx, Complex.real_smul]
    _ = ∫ y, f y * P (translateL2 g y) := by
      unfold H
      rw [← P.integral_comp_comm hI]
      simp only [map_smul, smul_eq_mul]
    _ = ∫ y, ∫ x, f y * (φ x * g (x-y)) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [hPair, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving g (rightMeasurePreserving y)] with x hx
      change f y * (φ x * translateL2 g y x) = _
      rw [show translateL2 g y x = g (x-y) from hx]
    _ = ∫ x, ∫ y, f y * (φ x * g (x-y)) :=
      (integral_integral_swap (integrable_pair_kernel f hf g φ)).symm
    _ = ∫ x, φ x * conv f g x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [show conv f g x = ∫ y, f y * g (x-y) from rfl, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    _ = ∫ x, ψ x • C x := by
      apply integral_congr_ae
      filter_upwards [hφ, hconv.coeFn_toLp] with x hx hy
      rw [hx, show C x = conv f g x from hy, Complex.real_smul]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
