import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicKernelReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WindowWeight

/-! Weighted multiplier localization on real-line (L^2). -/

noncomputable section
open MeasureTheory Set Complex Filter
open scoped ENNReal FourierTransform Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

variable (d : ℝ) [hd : Fact (0 < d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

def cellAt (w : ℝ → ℂ) (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖ ≤ W)
    (u : ComplexL2) : ComplexL2 :=
  extendCell d (periodicMultiplier (fun k => w ((k:ℝ)/(2*d))) W hW₀ (fun _k => hW _) (restrictToCell d u))

theorem extendCell_sub (u v : CellL2 d) :
    extendCell d (u-v) = extendCell d u - extendCell d v := by
  apply Lp.ext
  have he := cellPullback_ae d (Lp.coeFn_sub u v)
  have hh : ∀ᵐ x : ℝ ∂volume, x∈Ioo (-d) d →
      (u-v) (x : AddCircle (2*d)) = u (x : AddCircle (2*d))-v (x : AddCircle (2*d)) :=
    (ae_restrict_iff' measurableSet_Ioo).1 he
  filter_upwards [extendCell_ae d (u-v),extendCell_ae d u,extendCell_ae d v,
    Lp.coeFn_sub (extendCell d u) (extendCell d v),hh] with x h₁ h₂ h₃ h₄ h₅
  rw [h₄]
  change extendCell d (u-v) x = extendCell d u x-extendCell d v x
  rw [h₁,h₂,h₃]
  by_cases hx : x∈Ioo (-d) d
  · simp only [indicator_of_mem hx]
    exact h₅ hx
  · simp [hx]

theorem cellAt_diff_bound (w z : ℝ → ℂ) (W Z : ℝ) (hW₀ : 0 ≤ W) (hZ₀ : 0 ≤ Z)
    (hW : ∀ x, ‖w x‖ ≤ W) (hZ : ∀ x, ‖z x‖ ≤ Z)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ x, ‖w x-z x‖ ≤ δ) (u : ComplexL2) :
    ‖cellAt d w W hW₀ hW u-cellAt d z Z hZ₀ hZ u‖ ≤ δ*‖u‖ := by
  let S := periodicMultiplier (T:=2*d) (fun k : ℤ => w ((k:ℝ)/(2*d))) W hW₀ (fun k => hW _)
  let T := periodicMultiplier (T:=2*d) (fun k : ℤ => z ((k:ℝ)/(2*d))) Z hZ₀ (fun k => hZ _)
  let U := restrictToCell d u
  change ‖extendCell d (S U)-extendCell d (T U)‖ ≤ _
  rw [← extendCell_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [norm_extendCell_sq,mul_pow]
  have hST : ‖S-T‖ ≤ δ :=
    periodicMultiplier_diff_le _ _ _ _ hW₀ hZ₀ _ _ hδ₀ (fun k => hδ _)
  have hN := ((S-T).le_opNorm U).trans (mul_le_mul_of_nonneg_right hST (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
  rw [mul_pow] at h2
  have hd₀ : 0 ≤ 2*d := by linarith [hd.out]
  calc
    _ ≤ (2*d)*(δ^2*‖U‖^2) := mul_le_mul_of_nonneg_left h2 hd₀
    _ = δ^2*((2*d)*‖U‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_restrictToCell_sq d u) (sq_nonneg δ)

private theorem shiftedKernel_integrable_mul {K : ℝ → ℂ} (hK : Integrable K) {C : ℝ}
    (_hC : 0 ≤ C) (hB : ∀ t, ‖K t‖ ≤ C) (u : ComplexL2) (x : ℝ) :
    Integrable (fun y => K (x-y)*u y) := by
  have h₂ : MemLp K 2 volume := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).2
    ((hK.norm.const_mul C).mono' (hK.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun t => by
        have h := mul_le_mul_of_nonneg_right (hB t) (norm_nonneg (K t))
        simpa [pow_two,abs_of_nonneg (sq_nonneg ‖K t‖)] using h))
  exact (h₂.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul (Lp.memLp u)

theorem regularized_difference_ae (K w : ℝ → ℂ) {a C : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (hDK : ∀ t, ‖K t‖ ≤ C*Real.exp (-a*|t|)) (hK : Continuous K) (hKI : Integrable K)
    (hFourier : 𝓕 K = w)
    (hw : Measurable w) (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖ ≤ W)
    (v : ℝ → ℂ) (hv : Continuous v) (V : ℝ) (hV₀ : 0 ≤ V) (hV : ∀ x, ‖v x‖ ≤ V)
    (u : ComplexL2) :
    windowMult d v hv.measurable V hV₀ hV
      (lineMultiplier w hw W hW₀ hW u - cellAt d w W hW₀ hW u)
        =ᵐ[volume] kernelAction (derivativeErrorKernel d K v) u := by
  let L := lineMultiplier w hw W hW₀ hW u
  let P := cellAt d w W hW₀ hW u
  let T := periodicMultiplier (T:=2*d) (fun j : ℤ => w ((j:ℝ)/(2*d))) W hW₀ (fun j => hW _)
  have hL : L =ᵐ[volume] conv K u := by
    unfold L
    rw [lineMultiplier_eq_convolve K w hKI hw W hW₀ hW hFourier]
    exact convolveOperator_ae K hKI u
  have hP := extendCell_ae d (T (restrictToCell d u))
  have hPC := cellPullback_ae d (periodicMultiplier_kernel_readback d K hKI ha hC hDK
    hK.measurable w hFourier W hW₀ hW (restrictToCell d u))
  have hPC' := (ae_restrict_iff' measurableSet_Ioo).1 hPC
  have hMult := mulOperator_coeff (windowWeight d v) (windowWeight_measurable d hv.measurable)
    V hV₀ (windowWeight_norm_le d hV₀ hV) (L-P)
  have hBK (x : ℝ) : ‖K x‖ ≤ C :=
    (hDK x).trans (mul_le_of_le_one_right hC
      (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg ha.le (abs_nonneg x)])))
  obtain ⟨Q,hQ,hQb⟩ := periodizedCircle_has_bound d ha hC K hDK
  filter_upwards [hL,hP,hPC',hMult,Lp.coeFn_sub L P] with x h₁ h₂ h₃ h₄ h₅
  change windowMult d v hv.measurable V hV₀ hV (L-P) x = _
  unfold windowMult
  rw [h₄,h₅]
  change windowWeight d v x*(L x-P x) = _
  rw [h₁]
  change P x = _ at h₂
  rw [h₂]
  by_cases hx : x∈Ioo (-d) d
  · rw [windowWeight,indicator_of_mem hx,indicator_of_mem hx]
    have h3 := h₃ hx
    change T (restrictToCell d u) (x : AddCircle (2*d)) = _ at h3
    rw [h3,periodicKernel_apply_cell]
    have hR : Integrable (fun y => K (x-y)*u y) := shiftedKernel_integrable_mul hKI hC hBK u x
    have hPCnorm (y : ℝ) : ‖periodize d (fun t => K (x-t)) y‖ ≤ Q := by
      have h := hQb ((x-y:ℝ):AddCircle (2*d))
      rw [periodizedCircle_coe] at h
      convert h using 2
      unfold periodize
      calc
        _ = ∑' j : ℤ, K (x-(y+(2*d)*((-j:ℤ):ℝ))) :=
          ((Equiv.neg ℤ).tsum_eq (fun j : ℤ => K (x-(y+(2*d)*(j:ℝ))))).symm
        _ = _ := by
          apply tsum_congr
          intro j
          congr 1
          push_cast
          ring
    have hM : Measurable (periodize d (fun t => K (x-t))) :=
      Measurable.tsum fun j => hK.measurable.comp (by fun_prop)
    have hU : IntegrableOn (u : ℝ→ℂ) (Ioo (-d) d) :=
      integrableOn_Lp_of_measure_ne_top u (by norm_num) (by simp [Real.volume_Ioo])
    have hPi : IntegrableOn (fun y => periodize d (fun t => K (x-t)) y*u y) (Ioo (-d) d) :=
      hU.bdd_mul hM.aestronglyMeasurable (Filter.Eventually.of_forall hPCnorm)
    have hInd : (Ioo (-d) d).indicator (fun y => periodize d (fun t => K (x-t)) y*u y) =
        fun y => (Ioo (-d) d).indicator (periodize d (fun t => K (x-t))) y*u y :=
      funext (fun y => indicator_mul_left (Ioo (-d) d) (periodize d (fun t => K (x-t))) (u:ℝ→ℂ))
    have hPint : Integrable (fun y => (Ioo (-d) d).indicator (periodize d (fun t => K (x-t))) y*u y) := by
      rw [← hInd]
      exact (integrable_indicator_iff measurableSet_Ioo).2 hPi
    have hPc : (∫ y in Ioo (-d) d, periodize d (fun t => K (x-t)) y*u y) =
      ∫ y, (Ioo (-d) d).indicator (periodize d (fun t => K (x-t))) y*u y := by
      rw [← integral_indicator measurableSet_Ioo,hInd]
    rw [hPc,show conv K (u:ℝ→ℂ) = conv (u:ℝ→ℂ) K by
      apply convolution_symm
      ext
      exact mul_comm _ _]
    change v x*((∫ y, u y*K (x-y)) -
      ∫ y, (Ioo (-d) d).indicator (periodize d (fun t => K (x-t))) y*u y) = _
    simp_rw [mul_comm (u _) (K _)]
    rw [← integral_sub hR hPint,← integral_const_mul]
    unfold kernelAction
    apply integral_congr_ae
    filter_upwards with y
    rw [show derivativeErrorKernel d K v (x,y) = v x*periodError d (fun t => K (x-t)) y from
      by unfold derivativeErrorKernel; exact indicator_of_mem hx _]
    unfold periodError
    ring
  · unfold kernelAction
    simp [windowWeight,hx,derivativeErrorKernel]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
