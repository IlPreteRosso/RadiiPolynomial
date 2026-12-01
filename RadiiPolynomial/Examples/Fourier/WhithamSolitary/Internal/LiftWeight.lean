import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Young
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
The physical Sobolev lift and its reciprocal. The reciprocal lift has L² norm at most
3/4 when ν ≥ 1/4. The resulting graph-product constant is 3/σ² for both models.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def lift (ν x : ℝ) : ℝ := 1 + ν * (2*Real.pi*x)^2

theorem lift_pos {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) : 0 < lift ν x := by
  unfold lift
  positivity

theorem lift_split {ν : ℝ} (hν : 0 ≤ ν) (x y : ℝ) :
    lift ν x ≤ 2 * lift ν y + 2 * lift ν (x-y) := by
  unfold lift
  nlinarith [mul_nonneg hν (sq_nonneg (2*Real.pi*y-2*Real.pi*(x-y)))]

private def ratio (x : ℝ) := x / (1 + x^2)

private theorem ratio_tendsto_top : Tendsto ratio atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    unfold ratio
    have hx₀ : 0 < x := by linarith
    rw [← one_div, div_le_div_iff₀ (by positivity) hx₀]
    linarith

private theorem ratio_tendsto_bot : Tendsto ratio atBot (𝓝 0) := by
  have h := ratio_tendsto_top.neg.comp (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop)
  simp only [neg_zero] at h
  apply h.congr
  intro x
  simp [ratio, neg_div]

private theorem integral_inv_square : (∫ x : ℝ, ((1+x^2)⁻¹)^2) = Real.pi/2 := by
  let func := fun x : ℝ => (Real.arctan x + ratio x)/2
  have hD (x : ℝ) : HasDerivAt func (((1+x^2)⁻¹)^2) x := by
    have hd : 0 < 1+x^2 := by positivity
    have hr := (hasDerivAt_id x).div ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)) hd.ne'
    have h := ((Real.hasDerivAt_arctan' x).add hr).div_const 2
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.add_apply, Pi.pow_apply, one_mul]
      field_simp [hd.ne']
      ring
  have hI : Integrable (fun x : ℝ => ((1+x^2)⁻¹)^2) := by
    refine integrable_inv_one_add_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : 0 ≤ (1+x^2)⁻¹ := by positivity
    have hl : (1+x^2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ (by norm_num) (show (1:ℝ) ≤ 1+x^2 from le_add_of_nonneg_right (sq_nonneg x))
    nlinarith [mul_nonneg hn (sub_nonneg.2 hl)]
  have hlo : Tendsto func atBot (𝓝 (-(Real.pi/4))) := by
    have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).add ratio_tendsto_bot).div_const 2
    convert h using 2; ring
  have hup : Tendsto func atTop (𝓝 (Real.pi/4)) := by
    have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).add ratio_tendsto_top).div_const 2
    convert h using 2; ring
  rw [integral_of_hasDerivAt_of_tendsto hD hI hlo hup]
  ring

private theorem integral_pi_scaled_inv_square : (∫ x : ℝ, ((1+(Real.pi*x)^2)⁻¹)^2) = 1/2 := by
  rw [Measure.integral_comp_mul_left (g := fun x : ℝ => ((1+x^2)⁻¹)^2),
    integral_inv_square, abs_of_pos (inv_pos.2 Real.pi_pos), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem lift_reciprocal_norm {ν : ℝ} (hν : 1/4 ≤ ν) :
    MemLp (fun x => ((lift ν x)⁻¹ : ℂ)) 2 volume ∧
      lpNorm (fun x => ((lift ν x)⁻¹ : ℂ)) 2 volume ≤ 3/4 := by
  let f := fun x => ((lift ν x)⁻¹ : ℂ)
  let g := fun x : ℝ => ((1+(Real.pi*x)^2)⁻¹)^2
  have hm : AEStronglyMeasurable f volume := by
    unfold f lift
    fun_prop
  have hb : Integrable g := by
    refine (integrable_inv_one_add_mul_sq Real.pi_ne_zero).mono' (by unfold g; fun_prop)
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖((1+(Real.pi*x)^2)⁻¹)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : 0 ≤ (1+(Real.pi*x)^2)⁻¹ := by positivity
    have hl : (1+(Real.pi*x)^2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ (by norm_num) (show (1:ℝ) ≤ 1+(Real.pi*x)^2 from le_add_of_nonneg_right (sq_nonneg (Real.pi*x)))
    nlinarith [mul_nonneg hn (sub_nonneg.2 hl)]
  have hν₀ : 0 ≤ ν := by linarith
  have hpoint (x : ℝ) : ‖f x‖ ^ 2 ≤ g x := by
    have hfirst : 1+(Real.pi*x)^2 ≤ lift ν x := by
      unfold lift
      nlinarith [mul_nonneg (sub_nonneg.2 hν) (sq_nonneg (Real.pi*x))]
    have hR := inv_nonneg.2 (lift_pos hν₀ x).le
    have hN : ‖f x‖ = (lift ν x)⁻¹ := by
      change ‖((lift ν x : ℂ)⁻¹)‖ = _
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lift_pos hν₀ x)]
    rw [hN]
    exact pow_le_pow_left₀ hR (inv_anti₀ (by positivity) hfirst) 2
  have hInt : Integrable (fun x => ‖f x‖ ^ 2) := by
    refine hb.mono' (hm.norm.pow 2) ?_
    filter_upwards with x
    change ‖‖f x‖ ^ 2‖ ≤ g x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hInt, ?_⟩
  rw [lpNorm_two _ hm, Real.sqrt_le_left (by norm_num)]
  calc
    _ ≤ ∫ x, g x := integral_mono hInt hb hpoint
    _ = 1/2 := integral_pi_scaled_inv_square
    _ ≤ _ := by norm_num

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
