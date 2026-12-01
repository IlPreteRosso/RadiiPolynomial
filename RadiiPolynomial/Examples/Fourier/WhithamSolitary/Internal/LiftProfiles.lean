import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MomentIntegral

noncomputable section
open MeasureTheory Set Complex
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def onceInterior (m : GraphModel) (p : WaveData) (x : ℝ) : ℝ :=
  interiorCenter p x - m.lift*centerSecond p x

def squareLiftInterior (m : GraphModel) (p : WaveData) (x : ℝ) : ℝ :=
  (interiorCenter p x)^2-m.lift*centerSquareSecond p x

theorem χcomplex_integrable (p : WaveData) {f : ℝ → ℝ} (h : Continuous f) :
    Integrable (χcomplex p f) :=
  (integrable_indicator_iff measurableSet_Ioo).2
    ((Complex.continuous_ofReal.comp h).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)

theorem χcomplex_memLp (p : WaveData) {f : ℝ → ℝ} (h : Continuous f) :
    MemLp (χcomplex p f) 2 volume := by
  have hc := Complex.continuous_ofReal.comp h
  have hm : AEStronglyMeasurable (χcomplex p f) volume :=
    hc.aestronglyMeasurable.indicator measurableSet_Ioo
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hf : IntegrableOn (fun x => ‖(f x : ℂ)‖^2)
      (Ioo (-(p.halfWidth : ℝ)) p.halfWidth) volume :=
    (hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h' := (integrable_indicator_iff measurableSet_Ioo).2 hf
  apply h'.congr
  apply Filter.Eventually.of_forall
  intro x
  by_cases he : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
  · simp [χcomplex, indicator_of_mem he]
  · simp [χcomplex, indicator_of_notMem he]

theorem fourier_χ_linear (p : WaveData) (c s : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ξ : ℝ) :
    𝓕 (χcomplex p (fun x => c*f x+s*g x)) ξ =
      (c:ℂ)*𝓕 (χcomplex p f) ξ+(s:ℂ)*𝓕 (χcomplex p g) ξ := by
  let P := fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I)
  let F := fun x => P x * χcomplex p f x
  let G := fun x => P x * χcomplex p g x
  have hP : Continuous P := by unfold P; fun_prop
  have hpn (x : ℝ) : ‖P x‖ = 1 := by simp [P, Complex.norm_exp, Complex.mul_re]
  have hfI : Integrable F :=
    (χcomplex_integrable p hf).bdd_mul (c := 1) hP.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hpn x).le)
  have hgI : Integrable G :=
    (χcomplex_integrable p hg).bdd_mul (c := 1) hP.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hpn x).le)
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  change (∫ x, P x * χcomplex p (fun t => c*f t+s*g t) x) =
    (c:ℂ)*(∫ x, F x)+(s:ℂ)*(∫ x, G x)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hfI.const_mul _) (hgI.const_mul _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases ht : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
  · simp only [F,G,χcomplex,indicator_of_mem ht,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  · simp [F,G,χcomplex,indicator_of_notMem ht]

private theorem once_rewrite (m : GraphModel) (p : WaveData) :
    onceInterior m p = fun x => (1:ℝ)*interiorCenter p x+(-m.lift)*centerSecond p x := by
  funext x
  simp [onceInterior, sub_eq_add_neg, neg_mul]

private theorem square_rewrite (m : GraphModel) (p : WaveData) :
    squareLiftInterior m p = fun x => (1:ℝ)*(interiorCenter p x)^2+(-m.lift)*centerSquareSecond p x := by
  funext x
  simp [squareLiftInterior, sub_eq_add_neg, neg_mul]

theorem once_lift_fourier (m : GraphModel) (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) (ξ : ℝ) :
    𝓕 (χcomplex p (onceInterior m p)) ξ =
      (lift m.lift ξ : ℂ)*𝓕 (fun x => (p.center x : ℂ)) ξ := by
  rw [once_rewrite, fourier_χ_linear p _ _ (by unfold interiorCenter cosineTable; fun_prop)
    (by unfold centerSecond cosineTable; fun_prop), center_second_fourier p hd hp ξ]
  have he : χcomplex p (interiorCenter p) = fun x => (p.center x : ℂ) := by
    funext x
    by_cases ht : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
    · simp [χcomplex, WaveData.center, zeroExtension, interiorCenter, indicator_of_mem ht]
    · simp [χcomplex, WaveData.center, zeroExtension, indicator_of_notMem ht]
  rw [he]
  unfold RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift
  push_cast
  ring

theorem square_lift_fourier (m : GraphModel) (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) (ξ : ℝ) :
    𝓕 (χcomplex p (squareLiftInterior m p)) ξ =
      (lift m.lift ξ : ℂ)*𝓕 (fun x => ((p.center x ^ 2 : ℝ) : ℂ)) ξ := by
  rw [square_rewrite, fourier_χ_linear p _ _ (by unfold interiorCenter cosineTable; fun_prop)
    (by unfold centerSquareSecond centerSlope interiorCenter centerSecond cosineSlope cosineTable; fun_prop),
    center_square_second_fourier p hd hp ξ]
  have he : χcomplex p (fun x => (interiorCenter p x)^2) = fun x => ((p.center x ^ 2 : ℝ) : ℂ) := by
    funext x
    by_cases ht : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
    · simp [χcomplex, WaveData.center, zeroExtension, interiorCenter, indicator_of_mem ht]
    · simp [χcomplex, WaveData.center, zeroExtension, indicator_of_notMem ht]
  rw [he]
  unfold RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift
  push_cast
  ring

theorem twiceInterior_formula (m : GraphModel) (p : WaveData)
    (hrow : ∀ i, liftMode p i = cellLiftSymbol m p.halfWidth i) (x : ℝ) :
    twiceInterior p x = interiorCenter p x + (-2*m.lift)*centerSecond p x +
      m.lift^2*centerFourth p x := by
  unfold twiceInterior interiorCenter centerSecond centerFourth cosineTable twiceAmplitude
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hrow]
  have hm : (WaveData.cosineMultiplicity i.val : ℝ) = if i.val = 0 then 1 else 2 := by
    unfold WaveData.cosineMultiplicity
    split_ifs <;> norm_num
  rw [hm]
  unfold cellLiftSymbol cellCos cellFrequency derivTwoRows
  simp only [Int.cast_natCast]
  ring

theorem twice_lift_fourier (m : GraphModel) (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) (hrow : ∀ i, liftMode p i = cellLiftSymbol m p.halfWidth i) (ξ : ℝ) :
    𝓕 (χcomplex p (twiceInterior p)) ξ =
      (lift m.lift ξ : ℂ)^2*𝓕 (fun x => (p.center x : ℂ)) ξ := by
  let f := interiorCenter p
  let g := centerSecond p
  let h := centerFourth p
  have he : twiceInterior p = fun x => (1:ℝ)*((1:ℝ)*f x+(-2*m.lift)*g x) + (m.lift^2)*h x := by
    funext x
    simpa [f,g,h] using twiceInterior_formula m p hrow x
  have hf : Continuous f := by unfold f interiorCenter cosineTable; fun_prop
  have hg : Continuous g := by unfold g centerSecond cosineTable; fun_prop
  have hh : Continuous h := by unfold h centerFourth cosineTable; fun_prop
  have hfg : Continuous (fun x => (1:ℝ)*f x+(-2*m.lift)*g x) :=
    (hf.const_mul 1).add (hg.const_mul _)
  rw [he, fourier_χ_linear p 1 (m.lift^2) hfg hh ξ,
    fourier_χ_linear p 1 (-2*m.lift) hf hg ξ]
  have h2 : 𝓕 (χcomplex p g) ξ =
      -(((2*Real.pi*ξ : ℝ) : ℂ)^2)*𝓕 (fun x => (p.center x : ℂ)) ξ :=
    center_second_fourier p hd hp ξ
  have h4 : 𝓕 (χcomplex p h) ξ =
      (((2*Real.pi*ξ : ℝ) : ℂ)^4)*𝓕 (fun x => (p.center x : ℂ)) ξ := by
    have hf := p.center_fourier_fourth hd hp ξ
    dsimp only at hf
    have heq :
      (fun t : ℝ => (cellExtension (p.halfWidth : ℝ) (centerFourth p) t : ℂ)) =
        χcomplex p h := by
      funext t
      by_cases ht : t ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
      · simp [cellExtension, χcomplex, h, indicator_of_mem ht]
      · simp [cellExtension, χcomplex, h, indicator_of_notMem ht]
    change 𝓕 (fun t : ℝ => (cellExtension (p.halfWidth : ℝ) (centerFourth p) t : ℂ)) ξ = _ at hf
    rw [heq] at hf
    convert hf using 1
    have hi : Complex.I^4=1 := by
      calc
        _ = (Complex.I^2)^2 := by ring
        _ = _ := by simp [Complex.I_sq]
    rw [mul_pow,hi]
    push_cast
    ring
  have h0 : χcomplex p f = fun x => (p.center x : ℂ) := by
    funext x
    by_cases ht : x ∈ Ioo (-(p.halfWidth : ℝ)) p.halfWidth
    · simp [f, χcomplex, WaveData.center, zeroExtension, interiorCenter, indicator_of_mem ht]
    · simp [χcomplex, WaveData.center, zeroExtension, indicator_of_notMem ht]
  rw [h2,h4,h0]
  unfold RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift
  push_cast
  ring

theorem gravity_liftMode_exact (i : ℕ) :
    liftMode gravity i = cellLiftSymbol gravityModel gravity.halfWidth i := by
  change 1+4*((i : ℝ)/50)^2 = 1+(4/Real.pi^2)*((i : ℝ)*Real.pi/50)^2
  field_simp

theorem capillary_liftMode_exact (i : ℕ) :
    liftMode capillary i = cellLiftSymbol capillaryModel capillary.halfWidth i := by rfl

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
