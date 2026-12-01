import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LiftProfiles
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SpatialNorm

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem conv_right (K h : ℝ → ℂ) (x : ℝ) :
    conv K h x = ∫ t, K (x-t)*h t := by
  change (∫ y, K y*h (x-y)) = _
  have he := (volume.measurePreserving_sub_left x).integral_comp
    (show MeasurableEmbedding (fun t : ℝ => x-t) by
      have hm := ((Homeomorph.neg ℝ).trans (Homeomorph.addRight x)).measurableEmbedding
      convert hm using 1
      funext
      simp [sub_eq_add_neg, add_comm]) (fun t => K t*h (x-t))
  rw [← he]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change K (x-t)*h (x-(x-t)) = _
  rw [sub_sub_cancel]

private theorem exterior_integral (p : WaveData) (a : ℝ) (Q : ℝ)
    (_ha : 0 ≤ a) (_hQ : 0 ≤ Q)
    (hJ : (∫ t in Ioo (-(p.halfWidth : ℝ)) p.halfWidth,
      Real.exp (2*a*(t-p.halfWidth))*(twiceInterior p t)^2) ≤ Q) :
    (∫ t in Ioo (-(p.halfWidth : ℝ)) p.halfWidth,
      Real.exp (a*(t-p.halfWidth))*|twiceInterior p t|) ≤
      Real.sqrt (2*(p.halfWidth : ℝ))*Real.sqrt Q := by
  let d : ℝ := p.halfWidth
  let μ := (volume : Measure ℝ).restrict (Ioo (-d) d)
  let g := fun t : ℝ => Real.exp (a*(t-d))*|twiceInterior p t|
  have hgc : Continuous g := by unfold g twiceInterior cellCos; fun_prop
  have hfI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioo]⟩
  have hg : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq hgc.aestronglyMeasurable).2
    exact (hgc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Filter.Eventually.of_forall fun _ => zero_le_one) (Filter.Eventually.of_forall fun x => show 0 ≤ g x by unfold g; positivity)
    (by simpa using h1) (by simpa using hg)
  simp only [one_mul, Real.rpow_two, one_pow] at hh
  simp only [← Real.sqrt_eq_rpow] at hh
  change (∫ t, g t ∂μ) ≤ _
  refine hh.trans ?_
  have hM : ∫ t : ℝ, (1 : ℝ) ∂μ = 2*d := by
    unfold μ
    have hpos : 0 ≤ d := Nat.cast_nonneg _
    simp [measureReal_def, Real.volume_Ioo,show d- -d = 2*d by ring,hpos]
  rw [hM]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  calc
    _ = ∫ t, Real.exp (2*a*(t-d))*(twiceInterior p t)^2 ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change g t ^ 2 = Real.exp (2*a*(t-d))* (twiceInterior p t)^2
      dsimp [g]
      rw [mul_pow,sq_abs,pow_two (Real.exp _),← Real.exp_add]
      congr 2
      ring
    _ ≤ Q := hJ

theorem convolved_center_exterior {a C Q : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (p : WaveData) (K : ℝ → ℂ) (hK : Measurable K) (hKE : Function.Even K)
    (hdecay : ∀ x, ‖K x‖ ≤ C*Real.exp (-a*|x|))
    (hJ : (∫ t in Ioo (-(p.halfWidth : ℝ)) p.halfWidth,
      Real.exp (2*a*(t-p.halfWidth))*(twiceInterior p t)^2) ≤ Q) :
    let S := conv K (χcomplex p (twiceInterior p))
    let Q₀ := C*Real.sqrt (2*(p.halfWidth : ℝ))*Real.sqrt Q
    (∀ x : ℝ, (p.halfWidth : ℝ) ≤ x → ‖S x‖ ≤ Q₀*Real.exp (-a*(x-p.halfWidth))) ∧
      (∀ x : ℝ, x ≤ -(p.halfWidth : ℝ) → ‖S x‖ ≤ Q₀*Real.exp (-a*(-(p.halfWidth : ℝ)-x))) := by
  let d : ℝ := p.halfWidth
  let h := twiceInterior p
  let μ := (volume : Measure ℝ).restrict (Ioo (-d) d)
  let M := Real.sqrt (2*d)*Real.sqrt Q
  have hM : ∫ t, Real.exp (a*(t-d))*|h t| ∂μ ≤ M :=
    exterior_integral p a Q ha hQ hJ
  have hc : Continuous h := by unfold h twiceInterior cellCos; fun_prop
  have hχ : Function.Even (χcomplex p h) := by
    intro t
    have hmem : -t ∈ Ioo (-d) d ↔ t ∈ Ioo (-d) d := by
      constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
    have hh := twiceInterior_even p t
    by_cases ht : t ∈ Ioo (-d) d
    · have hn := hmem.mpr ht
      simp [χcomplex,indicator_of_mem ht,indicator_of_mem hn,d,h,hh]
    · have hn : -t ∉ Ioo (-d) d := fun h => ht (hmem.mp h)
      simp [χcomplex,indicator_of_notMem ht,indicator_of_notMem hn,d]
  have hSe : Function.Even (conv K (χcomplex p h)) := by
    intro x
    simp only [conv_right]
    have hv := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (fun t => K (-x-t)*χcomplex p h t)
    rw [← hv]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change K (-x- -t)*χcomplex p h (-t)=_
    rw [show -x- -t= -(x-t) by ring,hKE,hχ]
  have hR (x : ℝ) (hx : d ≤ x) :
      ‖conv K (χcomplex p h) x‖ ≤ C*M*Real.exp (-a*(x-d)) := by
    rw [conv_right]
    have he : (fun t => K (x-t)*χcomplex p h t) =
        (Ioo (-d) d).indicator (fun t => K (x-t)*(h t : ℂ)) := by
      funext t
      by_cases ht : t ∈ Ioo (-d) d
      · simp [χcomplex,indicator_of_mem ht,d]
      · simp [χcomplex,indicator_of_notMem ht,d]
    rw [he,integral_indicator measurableSet_Ioo]
    change ‖∫ t, K (x-t)*(h t : ℂ) ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    let c := C*Real.exp (-a*(x-d))
    have hgc' : Continuous (fun t => c*(Real.exp (a*(t-d))*|h t|)) := by fun_prop
    have hg : Integrable (fun t => c*(Real.exp (a*(t-d))*|h t|)) μ :=
      hgc'.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hP (t : ℝ) (ht : t ∈ Ioo (-d) d) :
        ‖K (x-t)*(h t : ℂ)‖ ≤ c*(Real.exp (a*(t-d))*|h t|) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hv := hdecay (x-t)
      rw [abs_of_nonneg (by linarith [ht.2])] at hv
      refine (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans_eq ?_
      dsimp only [c]
      rw [show -a*(x-t) = -a*(x-d)+a*(t-d) by ring, Real.exp_add]
      ring
    have hi : Integrable (fun t => ‖K (x-t)*(h t : ℂ)‖) μ := by
      have hM : Measurable (fun t : ℝ => K (x-t)*(h t : ℂ)) :=
        (hK.comp (show Measurable (fun t : ℝ => x-t) by fun_prop)).mul
          (Complex.continuous_ofReal.comp hc).measurable
      apply hg.mono' hM.norm.aestronglyMeasurable
      refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hP t ht
    have hu := setIntegral_mono_on hi hg measurableSet_Ioo hP
    change (∫ t, ‖K (x-t)*(h t : ℂ)‖ ∂μ) ≤ _
    refine hu.trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hM (mul_nonneg hC (Real.exp_nonneg _))).trans_eq (by
      dsimp [c,M]
      ring)
  refine ⟨?_,?_⟩
  · intro x hx
    simpa only [M, mul_assoc] using hR x hx
  · intro x hx
    have hh := hR (-x) (by linarith)
    rw [hSe x,show -x-d= -d-x by ring] at hh
    simpa only [M, mul_assoc] using hh

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
