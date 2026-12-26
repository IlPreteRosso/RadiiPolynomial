import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicConvolution
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LineConvolution
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WeightedError

noncomputable section
open MeasureTheory Set Complex Filter
open scoped ENNReal FourierTransform Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

variable (d : ℝ) [hd : Fact (0 < d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

private theorem circleConv_memLp {f g : AddCircle (2*d) → ℂ}
    (hF : Integrable f AddCircle.haarAddCircle) (hG : Measurable g)
    (Q : ℝ) (_hQ : 0 ≤ Q) (h : ∀ x, ‖g x‖ ≤ Q) :
    MemLp (circleConv f g) 2 AddCircle.haarAddCircle := by
  have hmeas := hF.aestronglyMeasurable.convolution (L:=ContinuousLinearMap.mul ℂ ℂ) hG.aestronglyMeasurable
  apply MemLp.of_bound hmeas ((∫ x, ‖f x‖ ∂AddCircle.haarAddCircle)*Q)
  refine Filter.Eventually.of_forall fun x => ?_
  calc
    _ ≤ ∫ y, ‖f y*g (x-y)‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [← integral_mul_const]
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hF.norm.mul_const _)
      exact Filter.Eventually.of_forall fun y => by
        change ‖f y*g (x-y)‖ ≤ ‖f y‖*Q
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

private theorem FourierCoeff_inj {u v : CellL2 d} (h : ∀ i, AddCircle.fourierCoeff u i = AddCircle.fourierCoeff v i) : u = v := by
  let B := @AddCircle.fourierBasis (2*d) _
  apply B.repr.injective
  ext i
  simpa only [B, AddCircle.fourierBasis_repr] using h i

theorem periodicMultiplier_kernel_readback (K : ℝ → ℂ) (hK : Integrable K) {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hD : ∀ t, ‖K t‖ ≤ C*Real.exp (-a*|t|)) (hM : Measurable K)
    (w : ℝ → ℂ) (hFourier : 𝓕 K = w) (D : ℝ) (hD₀ : 0 ≤ D) (hB : ∀ x, ‖w x‖ ≤ D)
    (v : CellL2 d) :
    (fun t => periodicMultiplier (fun k => w ((k:ℝ)/(2*d))) D hD₀ (fun k => hB _) v t)
      =ᵐ[AddCircle.haarAddCircle] circleConv v (fun t => (2*(d:ℂ))*periodizedCircle d K t) := by
  let G := fun t => (2*(d:ℂ))*periodizedCircle d K t
  have hF : Integrable (v : AddCircle (2*d) → ℂ) AddCircle.haarAddCircle :=
    (Lp.memLp v).integrable (by norm_num)
  have hg : Measurable G := (periodizedCircle_measurable d K hM).const_mul _
  obtain ⟨Q,hQ,h⟩ := periodizedCircle_has_bound d ha hC K hD
  have hGB (t : AddCircle (2*d)) : ‖G t‖ ≤ ‖2*(d:ℂ)‖*Q := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)
  have hGI : Integrable G AddCircle.haarAddCircle :=
    Integrable.of_bound hg.aestronglyMeasurable _ (Filter.Eventually.of_forall hGB)
  have hLp := circleConv_memLp d hF hg _ (by positivity) hGB
  have he : periodicMultiplier (fun k => w ((k:ℝ)/(2*d))) D hD₀ (fun k => hB _) v =
      hLp.toLp (circleConv v G) := by
    apply FourierCoeff_inj d
    intro k
    rw [periodicMultiplier_coeff, AddCircle.fourierCoeff_congr_ae hLp.coeFn_toLp, fourierCoeff_circleConv hF hGI,
      show AddCircle.fourierCoeff G k = (𝓕 K) ((k:ℝ)/(2*d)) from scaledPeriodized_fourier d K hK k,
      hFourier, mul_comm]
  rw [he]
  exact hLp.coeFn_toLp

theorem periodicKernel_apply_cell (K : ℝ → ℂ) (f : ComplexL2) (x : ℝ) :
    circleConv (restrictToCell d f) (fun t => (2*(d:ℂ))*periodizedCircle d K t) (x : AddCircle (2*d)) =
      ∫ y in Ioo (-d) d, periodize d (fun t => K (x-t)) y * f y := by
  have hd' : 0 < 2*d := by linarith [hd.out]
  unfold circleConv
  rw [convolution_def,AddCircle.integral_haarAddCircle,← AddCircle.integral_preimage (2*d) (-d),
    ← Measure.restrict_congr_set (show Ioo (-d) d =ᵐ[volume] Ioc (-d) (-d+2*d) by
      simpa [show -d+2*d=d by ring] using Ioo_ae_eq_Ioc (a:=-d) (b:=d))]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [restrictToCell_pullback d f] with y hy
  have he : (x : AddCircle (2*d))-(y : AddCircle (2*d)) = ((x-y:ℝ) : AddCircle (2*d)) :=
    (QuotientAddGroup.mk_sub _ x y).symm
  change (2*d)⁻¹ •
    (restrictToCell d f (y : AddCircle (2*d)) * ((2*(d:ℂ))*periodizedCircle d K (_-_))) = _
  rw [hy,he,periodizedCircle_coe, Complex.real_smul]
  have hP : periodize d K (x-y) = periodize d (fun t => K (x-t)) y := by
    unfold periodize
    calc
      _ = ∑' k : ℤ, K (x-y+(2*d)*((-k:ℤ):ℝ)) :=
        ((Equiv.neg ℤ).tsum_eq (fun k : ℤ => K (x-y+(2*d)*(k:ℝ)))).symm
      _ = _ := by
        apply tsum_congr
        intro k
        congr 1
        push_cast
        ring
  rw [hP]
  push_cast
  have hdC : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.out.ne'
  field_simp

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
