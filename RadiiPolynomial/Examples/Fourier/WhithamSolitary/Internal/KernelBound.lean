import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Young

/-! The L² norm of the difference kernel bounds the error of the periodized operator. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def kernelAction (K : ℝ × ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, K (x,y) * f y

/-- Hilbert–Schmidt bound on the actual kernel action on the real line. -/
theorem kernelAction_bound (K : ℝ × ℝ → ℂ) (f : ℝ → ℂ)
    (hK : MemLp K 2 ((volume : Measure ℝ).prod volume))
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    MemLp (kernelAction K f) 2 (volume : Measure ℝ) ∧
      (∫ x, ‖kernelAction K f x‖^2) ≤
        (∫ z, ‖K z‖^2 ∂(volume.prod volume)) * (∫ y, ‖f y‖^2) := by
  let k := fun p : ℝ × ℝ => ‖K p‖^2
  let F := ∫ y, ‖f y‖^2
  have hk : Integrable k (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  have hmajor : Integrable (fun x => (∫ y, k (x,y))*F) :=
    hk.integral_prod_left.mul_const F
  have hm : AEStronglyMeasurable (kernelAction K f) (volume : Measure ℝ) :=
    (hK.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_snd
      (μ := (volume : Measure ℝ)))).integral_prod_right'
  have hsm : ∀ᵐ x ∂(volume : Measure ℝ), AEStronglyMeasurable (fun y => K (x,y)) volume :=
    hK.aestronglyMeasurable.prodMk_left
  have hdom : ∀ᵐ x ∂(volume : Measure ℝ), ‖kernelAction K f x‖^2 ≤ (∫ y, k (x,y))*F := by
    filter_upwards [hsm, hk.prod_right_ae] with x hmx hix
    have hx : MemLp (fun y => K (x,y)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hmx).2 hix
    have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have h := integral_mul_norm_le_Lp_mul_Lq hp (by simpa using hx) (by simpa using hf)
    simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    have hb := (norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun y => K (x,y)*f y)).trans (by simpa only [norm_mul] using h)
    have he := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he
    exact he
  have hi : Integrable (fun x => ‖kernelAction K f x‖^2) := by
    apply hmajor.mono' (hm.norm.pow 2)
    filter_upwards [hdom] with x hx
    change ‖‖kernelAction K f x‖^2‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hi, ?_⟩
  have hh := integral_mono_ae hi hmajor hdom
  rwa [integral_mul_const, ← integral_prod _ hk] at hh

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
