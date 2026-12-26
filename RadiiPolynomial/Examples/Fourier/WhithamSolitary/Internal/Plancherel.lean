import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def complexReflect : ComplexL2 →L[ℝ] ComplexL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun ξ : ℝ => -ξ)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

def conjugateL2 : ComplexL2 →L[ℝ] ComplexL2 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume

def embedL2 : SpectralL2 →L[ℝ] ComplexL2 :=
  Complex.ofRealCLM.compLpL 2 volume

def realL2 : ComplexL2 →L[ℝ] SpectralL2 :=
  Complex.reCLM.compLpL 2 volume

theorem complexReflect_ae (z : ComplexL2) :
    complexReflect z =ᵐ[volume] (fun x => z (-x)) :=
  Lp.coeFn_compMeasurePreserving z (Measure.measurePreserving_neg volume)

theorem conjugateL2_ae (z : ComplexL2) :
    conjugateL2 z =ᵐ[volume] (fun x => conj (z x)) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL z

theorem embedL2_ae (z : SpectralL2) :
    embedL2 z =ᵐ[volume] (fun x => (z x : ℂ)) :=
  Complex.ofRealCLM.coeFn_compLpL z

theorem realL2_ae (z : ComplexL2) :
    realL2 z =ᵐ[volume] (fun x => (z x).re) :=
  Complex.reCLM.coeFn_compLpL z

theorem norm_embedL2 (z : SpectralL2) : ‖embedL2 z‖ = ‖z‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [embedL2_ae z] with x hx
  rw [hx, Complex.norm_real]

theorem re_embedL2 (z : SpectralL2) : realL2 (embedL2 z) = z := by
  apply Lp.ext
  filter_upwards [realL2_ae (embedL2 z), embedL2_ae z] with x hx h
  rw [hx, h, Complex.ofReal_re]

theorem embed_realL2_of_conj (z : ComplexL2) (h : conjugateL2 z = z) :
    embedL2 (realL2 z) = z := by
  apply Lp.ext
  have he := conjugateL2_ae z
  rw [h] at he
  filter_upwards [embedL2_ae (realL2 z), realL2_ae z, he] with x hx hy hc
  rw [hx, hy]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    linarith

theorem conj_embedL2 (z : SpectralL2) : conjugateL2 (embedL2 z) = embedL2 z := by
  apply Lp.ext
  filter_upwards [conjugateL2_ae (embedL2 z), embedL2_ae z] with x hx h
  rw [hx, h, Complex.conj_ofReal]

private theorem reflect_embedL2 (z : GraphState) : complexReflect (embedL2 z.1) = embedL2 z.1 := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (embedL2_ae z.1)
  filter_upwards [complexReflect_ae (embedL2 z.1), embedL2_ae z.1, h, graphState_even z]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  rw [show embedL2 z.1 (-x) = ((z.1 (-x) : ℝ) : ℂ) from h₃, h₄]

private theorem re_even (z : ComplexL2) (hz : complexReflect z = z) :
    realL2 z ∈ evenSpectralSubmodule := by
  change reflectSpectral (realL2 z) - realL2 z = 0
  apply sub_eq_zero.2
  apply Lp.ext
  have hr := complexReflect_ae z
  rw [hz] at hr
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (realL2_ae z)
  filter_upwards [Lp.coeFn_compMeasurePreserving (realL2 z)
    (Measure.measurePreserving_neg volume), realL2_ae z, h, hr] with x h₁ h₂ h₃ h₄
  change Lp.compMeasurePreserving (fun ξ : ℝ => -ξ) (Measure.measurePreserving_neg volume)
    (realL2 z) x = _
  rw [h₁, h₂]
  change (realL2 z) (-x) = (z x).re
  rw [show (realL2 z) (-x) = (z (-x)).re from h₃, ← h₄]

private def fourierL2 : ComplexL2 →L[ℝ] ComplexL2 :=
  ((Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

private def fourierInvL2 : ComplexL2 →L[ℝ] ComplexL2 :=
  ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

private theorem fourierL2_eq (z : ComplexL2) : fourierL2 z = 𝓕 z := rfl
private theorem fourierInvL2_eq (z : ComplexL2) : fourierInvL2 z = 𝓕⁻ z := rfl

private theorem reflect_fourierL2 (z : ComplexL2) :
    complexReflect (𝓕 z) = 𝓕⁻ z := by
  change complexReflect (fourierL2 z) = fourierInvL2 z
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top
  refine hd.induction_on z (isClosed_eq (complexReflect.continuous.comp fourierL2.continuous)
    fourierInvL2.continuous) ?_
  intro f
  change complexReflect (𝓕 (f.toLp 2)) = 𝓕⁻ (f.toLp 2)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    ((𝓕 f).coeFn_toLp (p := 2) two_ne_zero (μ := (volume : Measure ℝ)))
  filter_upwards [complexReflect_ae ((𝓕 f).toLp 2), h,
    (𝓕⁻ f).coeFn_toLp (p := 2) two_ne_zero (μ := (volume : Measure ℝ))] with x h₁ h₂ h₃
  rw [h₁, h₃]
  change ((𝓕 f).toLp 2 (volume : Measure ℝ) : ComplexL2) (-x) = (𝓕⁻ f) x
  change ((𝓕 f).toLp 2 (volume : Measure ℝ) : ComplexL2) (-x) = (𝓕 f) (-x) at h₂
  rw [h₂,
    SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]

theorem reflect_complex_involutive (z : ComplexL2) : complexReflect (complexReflect z) = z := by
  apply Lp.ext
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (complexReflect_ae z)
  filter_upwards [complexReflect_ae (complexReflect z), h] with x h₁ h₂
  rw [h₁]
  exact (show complexReflect z (-x) = z (- -x) from h₂).trans (by rw [neg_neg])

private theorem fourierL2_reflect (z : ComplexL2) : 𝓕 (complexReflect z) = 𝓕⁻ z := by
  have h := reflect_fourierL2 (𝓕⁻ z)
  rw [FourierInvPair.fourier_fourierInv_eq] at h
  rw [h, FourierInvPair.fourier_fourierInv_eq]

private theorem inverse_conj (f : ℝ → ℂ) (ξ : ℝ) :
    conj (𝓕 f ξ) = 𝓕⁻ (fun x => conj (f x)) ξ := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  congr 1
  funext x
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

private theorem conj_fourierL2 (z : ComplexL2) : conjugateL2 (𝓕 z) = 𝓕⁻ (conjugateL2 z) := by
  change conjugateL2 (fourierL2 z) = fourierInvL2 (conjugateL2 z)
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top
  refine hd.induction_on z (isClosed_eq (conjugateL2.continuous.comp fourierL2.continuous)
    (fourierInvL2.continuous.comp conjugateL2.continuous)) ?_
  intro f
  let g := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
  have h (x : ℝ) : g x = conj (f x) := rfl
  have he : conjugateL2 (f.toLp 2 : ComplexL2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [conjugateL2_ae (f.toLp 2),
      f.coeFn_toLp (p := 2) two_ne_zero (μ := (volume : Measure ℝ)),
      g.coeFn_toLp (p := 2) two_ne_zero (μ := (volume : Measure ℝ))] with x h₁ h₂ h₃
    rw [h₁, h₃, h, h₂]
  change conjugateL2 (𝓕 (f.toLp 2)) = 𝓕⁻ (conjugateL2 (f.toLp 2))
  rw [he, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq]
  apply Lp.ext
  filter_upwards [conjugateL2_ae ((𝓕 f).toLp 2),
    (𝓕 f).coeFn_toLp (p := 2) two_ne_zero (μ := (volume : Measure ℝ)),
    (𝓕⁻ g).coeFn_toLp (p := 2) two_ne_zero (μ := (volume : Measure ℝ))] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, inverse_conj]
  exact congrArg (fun q : ℝ → ℂ => 𝓕⁻ q x) (funext h).symm

private theorem real_fourier_even (u : GraphState) :
    complexReflect (𝓕 (embedL2 u.1)) = 𝓕 (embedL2 u.1) := by
  rw [reflect_fourierL2, ← fourierL2_reflect, reflect_embedL2]

private theorem real_fourier_real (u : GraphState) :
    conjugateL2 (𝓕 (embedL2 u.1)) = 𝓕 (embedL2 u.1) := by
  rw [conj_fourierL2, conj_embedL2, ← fourierL2_reflect, reflect_embedL2]

private def realFourierCLM : GraphState →L[ℝ] GraphState :=
  (realL2.comp (fourierL2.comp (embedL2.comp evenSpectralSubmodule.subtypeL))).codRestrict
    evenSpectralSubmodule (fun u => re_even _ (real_fourier_even u))

theorem embed_realFourierCLM (u : GraphState) :
    embedL2 (realFourierCLM u).1 = 𝓕 (embedL2 u.1) :=
  embed_realL2_of_conj _ (real_fourier_real u)

theorem realFourier_involutive (u : GraphState) : realFourierCLM (realFourierCLM u) = u := by
  apply Subtype.ext
  have hi := Function.LeftInverse.injective (f := embedL2) re_embedL2
  apply hi
  rw [embed_realFourierCLM, embed_realFourierCLM,
    show 𝓕 (embedL2 u.1) = 𝓕⁻ (embedL2 u.1) from
      (real_fourier_even u).symm.trans (reflect_fourierL2 _),
    FourierInvPair.fourier_fourierInv_eq]

/-- Classical forward Fourier integrals and the Fourier isometry agree
on the common L¹ and L² domain. -/
theorem forward_fourier_ae_L2 {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (fun ξ => (𝓕 (hf₂.toLp f) : ComplexL2) ξ) := by
  let F : ComplexL2 := hf₂.toLp f
  have he : complexReflect (𝓕⁻ F) = 𝓕 F := by
    rw [← reflect_fourierL2, reflect_complex_involutive]
  have hC := complexReflect_ae (𝓕⁻ F)
  rw [he] at hC
  have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (inverse_fourier_ae_L2 hf hf₂)
  filter_upwards [hC, hh] with x h₁ h₂
  change 𝓕⁻ f (-x) = (𝓕⁻ F : ComplexL2) (-x) at h₂
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h₂
  exact h₂.trans h₁.symm

/-- Plancherel restricted to the even real subspace. In these coordinates the
Fourier transform and its inverse are the same isometric involution. -/
def realPlancherel : GraphState ≃ₗᵢ[ℝ] GraphState :=
  LinearIsometryEquiv.ofSurjective
    ⟨realFourierCLM.toLinearMap, fun u => by
      change ‖realFourierCLM u‖ = ‖u‖
      calc
        _ = ‖embedL2 (realFourierCLM u).1‖ := (norm_embedL2 _).symm
        _ = ‖𝓕 (embedL2 u.1)‖ := congrArg norm (embed_realFourierCLM u)
        _ = ‖u‖ := (Lp.norm_fourier_eq _).trans (norm_embedL2 _)⟩
    (fun u => ⟨realFourierCLM u, realFourier_involutive u⟩)

theorem realPlancherel_coeff (u : GraphState) :
    embedL2 (realPlancherel u).1 = 𝓕 (embedL2 u.1) :=
  embed_realFourierCLM u

theorem realPlancherel_symm_coeff (u : GraphState) :
    embedL2 (realPlancherel.symm u).1 = 𝓕⁻ (embedL2 u.1) := by
  have h := realPlancherel_coeff (realPlancherel.symm u)
  rw [realPlancherel.apply_symm_apply] at h
  rw [h, FourierPair.fourierInv_fourier_eq]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
