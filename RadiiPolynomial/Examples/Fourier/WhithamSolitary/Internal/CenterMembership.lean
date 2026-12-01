import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CenterTail

/-!
The four vanishing traces of the finite cosine centers give a bounded Fourier
fourth-derivative identity. It gives weighted square integrability for both physical centers.
-/

noncomputable section
open MeasureTheory Set
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem symbol_upper {T : ℝ} (hT : 0 ≤ T) (hT' : T ≤ 3) (q : ℝ) :
    whithamSymbol T q ≤ 1+2*|q| := by
  suffices h : ∀ q : ℝ, 0 ≤ q → whithamSymbol T q ≤ 1+2*q by
    rcases le_total 0 q with hq | hq
    · simpa [abs_of_nonneg hq] using h q hq
    · simpa [abs_of_nonpos hq, whithamSymbol_neg] using h (-q) (neg_nonneg.2 hq)
  intro x hx
  by_cases hzero : x = 0
  · simp [hzero, whithamSymbol]
  rw [whithamSymbol, ite_eq_right hzero]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
  have ht : Real.tanh x / x ≤ 1 := (div_le_iff₀ hx').2 (by simpa using (tanh_enclosure hx).2)
  have hfac : 0 ≤ 1+T*x^2 := by positivity
  have hb := mul_le_mul_of_nonneg_right ht hfac
  rw [one_mul] at hb
  apply (Real.sqrt_le_sqrt hb).trans
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hT') (sq_nonneg x)]

private theorem symbol_nonneg (T q : ℝ) : 0 ≤ whithamSymbol T q := by
  unfold whithamSymbol
  split_ifs
  · norm_num
  · positivity

private theorem weight_times_linear_le (m : GraphModel)
    (hT : 0 ≤ m.surfaceTension) (hT' : m.surfaceTension ≤ 3)
    (hν : m.lift ≤ 3) (hc : |m.speed| ≤ 2) (ξ : ℝ) :
    m.weight ξ * (1+|ξ|) ≤ 18*(1+(2*Real.pi*ξ)^2)^2 := by
  let q := 2*Real.pi*ξ
  have hab : |ξ| ≤ |q| := by
    have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    simp only [q, abs_mul, abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (abs_nonneg ξ)
  have hM : |whithamSymbol m.surfaceTension q - m.speed| ≤ 3*(1+|q|) := by
    have h := abs_sub (whithamSymbol m.surfaceTension q) m.speed
    rw [abs_of_nonneg (symbol_nonneg _ _)] at h
    exact h.trans (by linarith [symbol_upper hT hT' q, abs_nonneg q])
  have hL : 1+m.lift*q^2 ≤ 3*(1+q^2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hν) (sq_nonneg q)]
  have hL0 : 0 ≤ 1+m.lift*q^2 := by
    have hw := m.weight_pos ξ
    change 0 < |whithamSymbol m.surfaceTension q - m.speed| * (1+m.lift*q^2) at hw
    rcases mul_pos_iff.1 hw with h | h
    · exact h.2.le
    · exact (not_lt_of_ge (abs_nonneg _)) h.1 |>.elim
  have hW : m.weight ξ ≤ (3*(1+|q|))*(3*(1+q^2)) :=
    mul_le_mul hM hL hL0 (by positivity)
  calc
    _ ≤ (3*(1+|q|))*(3*(1+q^2))*(1+|q|) :=
      mul_le_mul hW (by linarith) (by positivity) (by positivity)
    _ = 9*(1+q^2)*(1+|q|)^2 := by ring
    _ ≤ _ := by
      have h : (1+|q|)^2 ≤ 2*(1+q^2) := by
        nlinarith [sq_nonneg (|q|-1), sq_abs q]
      calc
        _ ≤ 9*(1+q^2)*(2*(1+q^2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by dsimp [q]; ring

private theorem bounded_center_fourier (w : WaveData) (hd : 0 < w.halfWidth)
    (hw : w.projectionChecks) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ξ : ℝ, (1+(2*Real.pi*ξ)^2)^2 * ‖𝓕 (fun x : ℝ => (w.center x : ℂ)) ξ‖ ≤ B := by
  let d : ℝ := w.halfWidth
  let W : Fin (w.order+1) → ℝ := fun n => (w.projected n : ℝ)
  let f : ℝ → ℂ := fun x => (w.center x : ℂ)
  let f4 : ℝ → ℂ := fun t =>
    (cellExtension d (cosineTable d (derivTwoRows d (derivTwoRows d W))) t : ℂ)
  let M := ∫ t, ‖f t‖
  let M4 := ∫ t, ‖f4 t‖
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hm4 : 0 ≤ M4 := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2*(M+M4), by positivity, fun ξ => ?_⟩
  let q := 2*Real.pi*ξ
  have h0 : ‖𝓕 f ξ‖ ≤ M :=
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) _ _
  have h4 : ‖𝓕 f4 ξ‖ ≤ M4 :=
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) _ _
  have he : 𝓕 f4 ξ = ((↑(-q : ℝ) : ℂ)*Complex.I)^4 * 𝓕 f ξ := by
    rw [show -q = -2*Real.pi*ξ by dsimp [q]; ring]
    exact w.center_fourier_fourth hd hw ξ
  have hq4 : 0 ≤ q^4 := by positivity
  rw [he, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, ← abs_pow, abs_of_nonneg hq4] at h4
  have hpoly : (1+q^2)^2 ≤ 2*(1+q^4) := by nlinarith [sq_nonneg (q^2-1)]
  change (1+q^2)^2 * ‖𝓕 f ξ‖ ≤ _
  calc
    _ ≤ (2*(1+q^4))*‖𝓕 f ξ‖ := mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
    _ = 2*(‖𝓕 f ξ‖ + q^4*‖𝓕 f ξ‖) := by ring
    _ ≤ _ := by linarith

theorem WaveData.weightedSpectrum_center_memLp (m : GraphModel) (w : WaveData)
    (hT : 0 ≤ m.surfaceTension) (hT' : m.surfaceTension ≤ 3)
    (hν : m.lift ≤ 3) (hc : |m.speed| ≤ 2)
    (hd : 0 < w.halfWidth) (hw : w.projectionChecks) :
    MemLp (weightedSpectrum m w.center) 2 volume := by
  obtain ⟨B, hB, hBnd⟩ := bounded_center_fourier w hd hw
  let f : ℝ → ℂ := fun t => (w.center t : ℂ)
  have hfi : Integrable f volume :=
    memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 w.center_integrable).ofReal)
  have hFc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hfi
  have hm : AEStronglyMeasurable (weightedSpectrum m w.center) volume := by
    change AEStronglyMeasurable (fun ξ => m.weight ξ*(𝓕 f ξ).re) volume
    exact (graphWeight_measurable _ _ _).aestronglyMeasurable.mul
      (Complex.continuous_re.comp hFc).aestronglyMeasurable
  have hG (ξ : ℝ) : ‖weightedSpectrum m w.center ξ‖ * (1+|ξ|) ≤ 18*B := by
    change ‖m.weight ξ*(𝓕 f ξ).re‖ * (1+|ξ|) ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (m.weight_pos ξ)]
    calc
      _ ≤ (m.weight ξ*‖𝓕 f ξ‖)*(1+|ξ|) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (m.weight_pos ξ).le) (by positivity)
      _ = (m.weight ξ*(1+|ξ|))*‖𝓕 f ξ‖ := by ring
      _ ≤ (18*(1+(2*Real.pi*ξ)^2)^2)*‖𝓕 f ξ‖ :=
        mul_le_mul_of_nonneg_right (weight_times_linear_le m hT hT' hν hc ξ) (norm_nonneg _)
      _ = 18*((1+(2*Real.pi*ξ)^2)^2*‖𝓕 f ξ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBnd ξ) (by norm_num)
  have hb : Integrable (fun ξ : ℝ => (18*B)^2 * (1+ξ^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine (memLp_two_iff_integrable_sq_norm hm).2 (hb.mono' (hm.norm.pow 2) ?_)
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
  have hden : 0 < 1+ξ^2 := by positivity
  refine (le_div_iff₀ hden).2 ?_
  calc
    _ ≤ ‖weightedSpectrum m w.center ξ‖^2 * (1+|ξ|)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [sq_abs ξ, abs_nonneg ξ]
    _ = (‖weightedSpectrum m w.center ξ‖ * (1+|ξ|))^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hG ξ) 2

theorem gravity_has_graph_center : ∃ u : GraphState, graphRealize gravityModel u = gravity.center := by
  refine gravity.exists_realized_center gravityModel (by decide) archive_projectionChecks.1 ?_
  refine gravity.weightedSpectrum_center_memLp gravityModel (by norm_num [gravityModel])
    (by norm_num [gravityModel]) ?_ (by norm_num [gravityModel]) (by decide) archive_projectionChecks.1
  change 4/Real.pi^2 ≤ (3 : ℝ)
  have h : (9 : ℝ) ≤ Real.pi^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 2
    norm_num at hh
    exact hh
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

theorem capillary_has_graph_center : ∃ u : GraphState, graphRealize capillaryModel u = capillary.center := by
  refine capillary.exists_realized_center capillaryModel (by decide) archive_projectionChecks.2 ?_
  exact capillary.weightedSpectrum_center_memLp capillaryModel (by norm_num [capillaryModel])
    (by norm_num [capillaryModel]) (by norm_num [capillaryModel]) (by norm_num [capillaryModel])
    (by decide) archive_projectionChecks.2

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
