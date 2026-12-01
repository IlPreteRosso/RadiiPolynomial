import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LineIntegralReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphProductRule
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphDense
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WindowWeight
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped FourierTransform SchwartzMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

structure WaveTerms (m : GraphModel) (p : WaveData) (a s : ℝ) where
  family : TermFamily m a
  width_pos : 0 < p.halfWidth
  traces : p.projectionChecks
  tension_nonneg : 0 ≤ m.surfaceTension
  lift_lower : 1/4 ≤ m.lift
  symbol_gap : HasSymbolGap m
  sign : ∀ ξ, |whithamSymbol m.surfaceTension (frequency ξ)-m.speed| =
    s*(whithamSymbol m.surfaceTension (frequency ξ)-m.speed)
  sign_sq : s*s = 1
  profile : ∀ k, actualTermProfile k p = derivativeProfile m p k
  amplitudeBound : CenterTerm → ℝ
  amplitude_nonneg : ∀ k, 0 ≤ amplitudeBound k
  amplitude : ∀ k x, ‖(actualTermProfile k p x:ℂ)‖ ≤ amplitudeBound k
  localBound : ∀ k, ‖gravityLocal m k‖ ≤ 1

namespace WaveTerms
variable {m : GraphModel} {p : WaveData} {a s : ℝ} (P : WaveTerms m p a s)
include P

theorem fullAngular_continuous (k : CenterTerm) : Continuous (fullAngularTerm m k) :=
  (P.family.continuous_angularTerm k).sub continuous_const

theorem fullAngular_bound (k : CenterTerm) (x : ℝ) : ‖fullAngularTerm m k x‖ ≤ 1201 :=
  (norm_sub_le _ _).trans ((add_le_add (P.family.norm_angularTerm k x) (P.localBound k)).trans (by norm_num))

def profileMultiplier (k : CenterTerm) : ComplexL2 →L[ℂ] ComplexL2 :=
  windowMult p.halfWidth (fun x => (actualTermProfile k p x:ℂ))
    (Complex.continuous_ofReal.comp (actualTermProfile_continuous k p)).measurable
    (P.amplitudeBound k) (P.amplitude_nonneg k) (P.amplitude k)

def lineTerm (k : CenterTerm) : ComplexL2 →L[ℂ] ComplexL2 :=
  (P.profileMultiplier k).comp (lineMultiplier (fullAngularTerm m k)
    (P.fullAngular_continuous k).measurable 1201 (by norm_num) (P.fullAngular_bound k))

def lineSum : ComplexL2 →L[ℂ] ComplexL2 := P.lineTerm .zero + P.lineTerm .first + P.lineTerm .second

omit P in
private theorem integrable_frequency_factor {u : ℝ → ℂ}
    (h : Integrable (fun x => derivativeFrequency x*u x)) :
    Integrable (fun x => x • u x) := by
  let c : ℂ := Complex.I * ((2*Real.pi:ℝ):ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
  apply (h.const_mul c⁻¹).congr
  filter_upwards with t
  change c⁻¹*(derivativeFrequency t*u t) = t • u t
  rw [Complex.real_smul,show derivativeFrequency t = c*t from by
    unfold derivativeFrequency frequency c; push_cast; ring]
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

private theorem sign_zero_spectrum (f : GraphState) (ξ : ℝ) :
    fullAngularTerm m .zero ξ*(f.1 ξ:ℂ) = (s:ℂ)*graphSpectrum m f ξ := by
  rw [fullAngular_zero m P.tension_nonneg]
  let L : ℝ := whithamSymbol m.surfaceTension (frequency ξ)-m.speed
  let W := RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ
  have hL : L ≠ 0 := by
    have hG := P.symbol_gap (frequency ξ)
    intro h
    change L=0 at h
    change m.gap ≤ |L| at hG
    rw [h,abs_zero] at hG
    linarith [m.gap_pos]
  have hW : W ≠ 0 := by unfold W RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift; have h := P.lift_lower; positivity
  have hs : s ≠ 0 := by nlinarith [P.sign_sq]
  have hweight : m.weight ξ = |L| * W := rfl
  unfold graphSpectrum
  rw [hweight,← Complex.ofReal_sub]
  change ((L:ℂ)*(W:ℂ))⁻¹ * (f.1 ξ:ℂ) = (s:ℂ)*((f.1 ξ:ℂ)*(((|L| * W)⁻¹:ℝ):ℂ))
  rw [show |L|=s*L from P.sign ξ]
  push_cast
  have hLs : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL
  have hWs : (W:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW
  have hss : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  field_simp

private theorem dense_line_readback (center f : GraphState)
    (hC : graphRealize m center = p.center)
    (hI : Integrable (f.1 : ℝ→ℝ)) :
    embedL2 ((physicalNonlinear s (graphProductCLM m P.symbol_gap P.lift_lower) center)
      (realPlancherel.symm f)).1 = P.lineSum (embedL2 (realPlancherel.symm f).1) := by
  let u := realPlancherel.symm f
  let U := embedL2 u.1
  let A := fun x => (f.1 x:ℂ)
  have hFU : 𝓕 U = embedL2 f.1 := by
    rw [← realPlancherel_coeff,realPlancherel.apply_symm_apply]
  have hA := (embedL2_ae f.1)
  have hA' : (fun x => (𝓕 U : ComplexL2) x) =ᵐ[volume] A := by
    rw [hFU]
    exact hA
  have hAI : Integrable A := hI.ofReal
  have hFUI := hAI.congr hA'.symm
  let S := fun k x => fullAngularTerm m k x*A x
  have hSI (k : CenterTerm) : Integrable (S k) :=
    hAI.bdd_mul (P.fullAngular_continuous k).aestronglyMeasurable
      (Filter.Eventually.of_forall (P.fullAngular_bound k))
  let w : ℝ → ℂ := 𝓕⁻ (S .zero)
  let w' : ℝ → ℂ := 𝓕⁻ (S .first)
  let wL : ℝ → ℂ := 𝓕⁻ (S .second)
  let S₂ := fun x => derivativeFrequency x * S .first x
  let w'' : ℝ → ℂ := 𝓕⁻ S₂
  have h1 (x : ℝ) : S .first x = derivativeFrequency x*S .zero x := by
    unfold S
    rw [fullAngular_first,mul_assoc]
  have h2 (x : ℝ) : S .second x = S .zero x-(m.lift:ℂ)*S₂ x := by
    unfold S₂ S
    rw [term_multiplier_deriv2_identity m P.tension_nonneg (by linarith [P.lift_lower]),
      fullAngular_first]
    ring
  have hν : (m.lift:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [P.lift_lower])
  have hS₂ : Integrable S₂ := by
    apply (((hSI .zero).sub (hSI .second)).const_mul (m.lift:ℂ)⁻¹).congr
    filter_upwards with x
    change (m.lift:ℂ)⁻¹ * (S .zero x-S .second x)=S₂ x
    rw [h2,sub_sub_cancel,← mul_assoc,inv_mul_cancel₀ hν,one_mul]
  have hW (x : ℝ) : HasDerivAt w (w' x) x := by
    have hi : Integrable (fun x => derivativeFrequency x*S .zero x) := by simpa only [← h1] using hSI .first
    simpa only [← h1] using inverse_hasDerivAt (hSI .zero) (integrable_frequency_factor hi) x
  have hW' (x : ℝ) : HasDerivAt w' (w'' x) x :=
    inverse_hasDerivAt (hSI .first) (integrable_frequency_factor hS₂) x
  have hW'' : Continuous w'' :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hS₂
  have hwL : wL = fun x => w x-(m.lift:ℂ)*w'' x := by
    unfold wL
    rw [show S .second = (fun x => S .zero x-(m.lift:ℂ)*S₂ x) from funext h2]
    exact inverse_fourier_sub_smul _ (hSI .zero) hS₂
  have hwU (x : ℝ) : w x = (s:ℂ)*(graphRealize m f x:ℂ) := by
    change 𝓕⁻ (fun t => fullAngularTerm m .zero t*(f.1 t:ℂ)) x = _
    simp_rw [P.sign_zero_spectrum]
    rw [graphRealize_complex]
    simp only [Real.fourierInv_eq',smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  let G := graphCenterProduct m p w w' w''
  have hGF (ξ : ℝ) : 𝓕 G ξ = 2*(RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ:ℂ)*
      𝓕 (fun x => (p.center x:ℂ)*w x) ξ :=
    fourier_graphCenterProduct m p P.width_pos P.traces hW hW' hW'' ξ
  have hGI : Integrable G := integrable_cell_indicator
    (graphCenterProduct_continuous_inside m p
      (continuous_iff_continuousAt.2 fun x => (hW x).continuousAt)
      (continuous_iff_continuousAt.2 fun x => (hW' x).continuousAt) hW'')
  have hLine (k : CenterTerm) :
      (fun x => lineMultiplier (fullAngularTerm m k) (P.fullAngular_continuous k).measurable
          1201 (by norm_num) (P.fullAngular_bound k) U x) =ᵐ[volume] 𝓕⁻ (S k) := by
    refine (lineMultiplier_ae_inverse _ _ _ _ _ U hFUI).trans ?_
    have he : (fun x => fullAngularTerm m k x * (𝓕 U : ComplexL2) x) =ᵐ[volume] S k :=
      hA'.mono fun x hx => congrArg (fun t => fullAngularTerm m k x*t) hx
    exact Filter.Eventually.of_forall fun x => by
      simp only [Real.fourierInv_eq_fourier_neg]
      exact Real.fourier_congr_ae he (-x)
  have hOut (k : CenterTerm) :
      (fun x => P.lineTerm k U x) =ᵐ[volume]
      fun x => windowWeight p.halfWidth (fun z => (actualTermProfile k p z:ℂ)) x * (𝓕⁻ (S k)) x := by
    let M := fun x => (actualTermProfile k p x:ℂ)
    have hM : Measurable M := (Complex.continuous_ofReal.comp (actualTermProfile_continuous k p)).measurable
    have hP := mulOperator_coeff (windowWeight p.halfWidth M) (windowWeight_measurable _ hM)
      (P.amplitudeBound k) (P.amplitude_nonneg k) (windowWeight_norm_le _ (P.amplitude_nonneg k) (P.amplitude k))
      (lineMultiplier (fullAngularTerm m k)
        (P.fullAngular_continuous k).measurable 1201 (by norm_num) (P.fullAngular_bound k) U)
    exact hP.trans ((hLine k).mono fun x hx => congrArg (fun t => _ * t) hx)
  have hSum : (P.lineSum U : ℝ→ℂ) =ᵐ[volume] G := by
    filter_upwards [hOut .zero,hOut .first,hOut .second,
      Lp.coeFn_add (P.lineTerm .zero U) (P.lineTerm .first U),
      Lp.coeFn_add (P.lineTerm .zero U+P.lineTerm .first U) (P.lineTerm .second U)] with x h0 h1 h2 h3 h4
    change (P.lineTerm .zero U+P.lineTerm .first U+P.lineTerm .second U) x = G x
    rw [h4]
    change (P.lineTerm .zero U+P.lineTerm .first U) x+P.lineTerm .second U x = _
    rw [h3]
    change P.lineTerm .zero U x+P.lineTerm .first U x+P.lineTerm .second U x = _
    rw [h0,h1,h2]
    change windowWeight _ _ x*w x+windowWeight _ _ x*w' x+windowWeight _ _ x*wL x = _
    rw [hwL]
    unfold G graphCenterProduct windowWeight
    rw [P.profile .zero,P.profile .first,P.profile .second]
    by_cases hx : x∈Ioo (-(p.halfWidth:ℝ)) p.halfWidth <;> simp [hx]
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have hRF := forward_fourier_ae_L2 hGI ((Lp.memLp (P.lineSum U)).ae_eq hSum)
  have hLp : ((Lp.memLp (P.lineSum U)).ae_eq hSum).toLp G = P.lineSum U := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans hSum.symm
  rw [hLp] at hRF
  change embedL2 ((physicalNonlinear s (graphProductCLM m P.symbol_gap P.lift_lower) center) u).1 = _
  apply F.injective
  have hLin (y : GraphState) : F (embedL2 (realPlancherel.symm y).1) = embedL2 y.1 := by
    change 𝓕 (embedL2 (realPlancherel.symm y).1) = _
    rw [realPlancherel_symm_coeff,FourierInvPair.fourier_fourierInv_eq]
  let B := graphProductCLM m P.symbol_gap P.lift_lower
  have hComm : B.flip center f = B center f := graphProduct_comm m P.symbol_gap P.lift_lower f center
  have hEq : (physicalNonlinear s B center) u = s • (realPlancherel.symm (B center f+B center f)) := by
    change s • (realPlancherel.symm ((B center+B.flip center) (realPlancherel u))) = _
    rw [realPlancherel.apply_symm_apply,add_apply,hComm]
  rw [hEq]
  change F (embedL2 (s • (realPlancherel.symm (B center f+B center f)).1)) = F (P.lineSum U)
  rw [map_smul]
  change F ((s:ℂ) • embedL2 (realPlancherel.symm (B center f+B center f)).1) = _
  rw [map_smul,hLin]
  change (s:ℂ) • embedL2 ((B center f).1 + (B center f).1) = _
  rw [map_add]
  apply Lp.ext
  have hB := graphProductCLM_fourier m P.symbol_gap P.lift_lower center f
  let V := embedL2 (B center f).1
  filter_upwards [hRF, embedL2_ae (B center f).1, hB, Lp.coeFn_smul (s:ℂ) (V+V),
    Lp.coeFn_add V V] with x hx hV hB' hS hV'
  change ((s:ℂ) • (V+V)) x = F (P.lineSum U) x
  rw [hS]
  change (s:ℂ) * (V+V) x = _
  rw [hV']
  change (s:ℂ) * (V x+V x) = _
  rw [show V x = ((B center f).1 x:ℂ) from hV]
  change 𝓕 G x = F (P.lineSum U) x at hx
  rw [hB',← hx,hGF,hC]
  have he : 𝓕 (fun x => (p.center x:ℂ)*w x) x =
      (s:ℂ)*𝓕 (fun x => (p.center x:ℂ)*(graphRealize m f x:ℂ)) x := by
    simp_rw [hwU,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  rw [he]
  unfold lifted
  ring

theorem lineSum_graph_readback (center : GraphState) (hC : graphRealize m center=p.center)
    (u : GraphState) :
    embedL2 ((physicalNonlinear s (graphProductCLM m P.symbol_gap P.lift_lower) center) u).1 =
      P.lineSum (embedL2 u.1) := by
  let B := graphProductCLM m P.symbol_gap P.lift_lower
  let G := embedL2.comp (evenSpectralSubmodule.subtypeL.comp
    ((physicalNonlinear s B center).comp realPlancherel.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  let H := (P.lineSum.restrictScalars ℝ).comp (embedL2.comp
    (evenSpectralSubmodule.subtypeL.comp realPlancherel.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  have h : G ∘ denseEvenSchwartz = H ∘ denseEvenSchwartz := by
    funext f
    exact P.dense_line_readback center _ hC (denseEvenSchwartz_integrable f)
  have he := congrFun (denseRange_evenSchwartz.equalizer G.continuous H.continuous h) (realPlancherel u)
  change embedL2 ((physicalNonlinear s B center) (realPlancherel.symm (realPlancherel u))).1 =
    P.lineSum (embedL2 (realPlancherel.symm (realPlancherel u)).1) at he
  rwa [realPlancherel.symm_apply_apply] at he

end WaveTerms
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
