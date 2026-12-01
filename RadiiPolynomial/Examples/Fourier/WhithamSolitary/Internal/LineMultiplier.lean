import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The a.e. real even subspace, used in either physical or spectral coordinates. -/
def ofEven (f : ℝ → ℝ) (hf : MemLp f 2 volume)
    (he : (fun x => f (-x)) =ᵐ[volume] f) : GraphState := by
  refine ⟨hf.toLp f, ?_⟩
  change reflectSpectral (hf.toLp f) - hf.toLp f = 0
  apply sub_eq_zero.2
  change Lp.compMeasurePreserving (fun x : ℝ => -x) (Measure.measurePreserving_neg volume)
    (hf.toLp f) = hf.toLp f
  rw [Lp.toLp_compMeasurePreserving hf (Measure.measurePreserving_neg volume)]
  exact MemLp.toLp_congr _ _ he

theorem ofEven_ae (f : ℝ → ℝ) (hf : MemLp f 2 volume)
    (he : (fun x => f (-x)) =ᵐ[volume] f) :
    (fun x => (ofEven f hf he).1 x) =ᵐ[volume] f := hf.coeFn_toLp

theorem evenLp_ext {a b : GraphState}
    (h : (fun x => a.1 x) =ᵐ[volume] (fun x => b.1 x)) : a = b :=
  Subtype.ext (Lp.ext h)

private theorem mul_mem (w : ℝ → ℝ) (hw : Measurable w) (C : ℝ)
    (hC : ∀ x, ‖w x‖ ≤ C) (u : GraphState) :
    MemLp (fun x => w x * u.1 x) 2 volume :=
  (memLp_top_of_bound hw.aestronglyMeasurable C (Filter.Eventually.of_forall hC)).mul (Lp.memLp u.1)

private def mulEven (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : GraphState) : GraphState :=
  ofEven _ (mul_mem w hw C hC u) (by
    filter_upwards [graphState_even u] with x h
    rw [hE x, show u.1 (-x) = u.1 x from h])

private theorem mulEven_ae (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : GraphState) :
    (fun x => (mulEven w hw hE C hC u).1 x) =ᵐ[volume] (fun x => w x * u.1 x) :=
  ofEven_ae ..

private theorem mulEven_norm (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : GraphState) :
    ‖mulEven w hw hE C hC u‖ ≤ C * ‖u‖ := by
  have hC₀ : 0 ≤ C := (norm_nonneg (w 0)).trans (hC 0)
  have hB : MemLp (fun x => C * ‖u.1 x‖) 2 volume := (Lp.memLp u.1).norm.const_mul C
  have h := lpNorm_mono_real hB (f := fun x => w x * u.1 x) (fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  calc
    ‖mulEven w hw hE C hC u‖ = lpNorm (fun x => w x * u.1 x) 2 volume :=
      Lp.norm_toLp _ (mul_mem w hw C hC u)
    _ ≤ lpNorm (fun x => C * ‖u.1 x‖) 2 volume := h
    _ = C * lpNorm (fun x => ‖u.1 x‖) 2 volume := by
      rw [show (fun x => C * ‖u.1 x‖) = C • (fun x => ‖u.1 x‖) from rfl,
        lpNorm_const_smul]
      simp [abs_of_nonneg hC₀]
    _ = C * ‖u‖ := by
      rw [lpNorm_norm (Lp.aestronglyMeasurable u.1)]
      rfl

/-- Multiplication by a bounded measurable even real function on the line. -/
def evenMultiplier (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) : GraphState →L[ℝ] GraphState := by
  let A := mulEven w hw hE C hC
  refine ({ toFun := A
            map_add' := ?_
            map_smul' := ?_ } : GraphState →ₗ[ℝ] GraphState).mkContinuous C
      (mulEven_norm w hw hE C hC)
  · intro u v
    apply evenLp_ext
    filter_upwards [mulEven_ae w hw hE C hC (u+v), mulEven_ae w hw hE C hC u,
      mulEven_ae w hw hE C hC v, Lp.coeFn_add u.1 v.1, Lp.coeFn_add (A u).1 (A v).1]
      with x h₀ h₁ h₂ h₃ h₄
    change (A (u+v)).1 x = ((A u).1+(A v).1 : SpectralL2) x
    rw [h₄, h₀]
    change w x * ((u.1+v.1 : SpectralL2) x) =
      (mulEven w hw hE C hC u).1 x + (mulEven w hw hE C hC v).1 x
    rw [h₁, h₂, h₃]
    exact mul_add _ _ _
  · intro c u
    apply evenLp_ext
    filter_upwards [mulEven_ae w hw hE C hC (c • u), mulEven_ae w hw hE C hC u,
      Lp.coeFn_smul c u.1, Lp.coeFn_smul c (A u).1] with x h₀ h₁ h₂ h₃
    change (A (c • u)).1 x = (c • (A u).1 : SpectralL2) x
    rw [h₃, h₀]
    change w x * ((c • u.1 : SpectralL2) x) = c * (A u).1 x
    rw [h₂, h₁]
    change w x * (c * u.1 x) = c * (w x * u.1 x)
    ring

theorem evenMultiplier_ae (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : GraphState) :
    (fun x => (evenMultiplier w hw hE C hC u).1 x) =ᵐ[volume] (fun x => w x * u.1 x) :=
  mulEven_ae w hw hE C hC u

theorem evenMultiplier_norm_le (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) :
    ‖evenMultiplier w hw hE C hC‖ ≤ C :=
  (evenMultiplier w hw hE C hC).opNorm_le_bound ((norm_nonneg _).trans (hC 0))
    (mulEven_norm w hw hE C hC)

theorem evenMultiplier_lower (w : ℝ → ℝ) (hw : Measurable w) (hE : Function.Even w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) {δ : ℝ} (hδ : ∀ x, δ ≤ w x) (u : GraphState) :
    δ * ‖u‖ ^ 2 ≤ ⟪evenMultiplier w hw hE C hC u, u⟫ := by
  let M := evenMultiplier w hw hE C hC
  have hI : Integrable (fun x => (u.1 x)^2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp u.1).integrable_norm_rpow (by norm_num) (by norm_num)
  have hL : ∫ x, (u.1 x)^2 = ‖u‖ ^ 2 := by
    change (∫ x, (u.1 x)^2) = ‖u.1‖ ^ 2
    have h := real_inner_self_eq_norm_sq u.1
    rw [MeasureTheory.L2.inner_def] at h
    simpa only [Real.inner_apply, pow_two] using h
  change δ * ‖u‖ ^ 2 ≤ ⟪(M u).1, u.1⟫
  rw [MeasureTheory.L2.inner_def, ← hL, ← integral_const_mul]
  apply integral_mono_ae (hI.const_mul δ) (MeasureTheory.L2.integrable_inner (M u).1 u.1)
  filter_upwards [evenMultiplier_ae w hw hE C hC u] with x hx
  rw [Real.inner_apply, hx, mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right (hδ x) (sq_nonneg _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
