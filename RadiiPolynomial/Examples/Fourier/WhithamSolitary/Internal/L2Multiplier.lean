import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FourierProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Bounded multiplication in a specified \(L^2\) measure and its
real-line Fourier transport. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem multiplier_mem (w : α → ℂ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : Lp ℂ 2 μ) :
    MemLp (fun x => w x*u x) 2 μ :=
  (memLp_top_of_bound hw.aestronglyMeasurable C (Filter.Eventually.of_forall hC)).mul (Lp.memLp u)

def mulLp (w : α → ℂ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (multiplier_mem w hw C hC u).toLp _

theorem mulLp_coeff (w : α → ℂ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ x, ‖w x‖ ≤ C) (u : Lp ℂ 2 μ) :
    (fun x => mulLp w hw C hC u x) =ᵐ[μ] (fun x => w x*u x) :=
  (multiplier_mem w hw C hC u).coeFn_toLp

theorem mulLp_norm (w : α → ℂ) (hw : Measurable w)
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C) (u : Lp ℂ 2 μ) :
    ‖mulLp w hw C hC u‖ ≤ C*‖u‖ := by
  have hB : MemLp (fun x => C*‖u x‖) 2 μ := (Lp.memLp u).norm.const_mul C
  have h := lpNorm_mono_real hB (f := fun x => w x*u x) (fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  calc
    _ = lpNorm (fun x => w x*u x) 2 μ := Lp.norm_toLp _ (multiplier_mem w hw C hC u)
    _ ≤ lpNorm (fun x => C*‖u x‖) 2 μ := h
    _ = C*lpNorm (fun x => ‖u x‖) 2 μ := by
      rw [show (fun x => C*‖u x‖) = C • (fun x => ‖u x‖) from rfl, lpNorm_const_smul]
      simp [abs_of_nonneg hC₀]
    _ = C*‖u‖ := by rw [lpNorm_norm (Lp.aestronglyMeasurable _)]; rfl

/-- A bounded measurable scalar acts on the \(L^2\) space by pointwise
multiplication. The bound and the measure remain explicit. -/
def mulOperator (w : α → ℂ) (hw : Measurable w)
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let F : Lp ℂ 2 μ → Lp ℂ 2 μ := mulLp w hw C hC
  apply LinearMap.mkContinuous (C:=C) ({ toFun := F, map_add' := ?_, map_smul' := ?_ } : _ →ₗ[ℂ] _)
  · exact mulLp_norm w hw C hC₀ hC
  · intro x y
    apply Lp.ext
    filter_upwards [mulLp_coeff w hw C hC (x+y), mulLp_coeff w hw C hC x,
      mulLp_coeff w hw C hC y, Lp.coeFn_add x y, Lp.coeFn_add (F x) (F y)]
      with z h₁ h₂ h₃ h₄ h₅
    change F (x+y) z = (F x+F y) z
    rw [h₅]
    change mulLp w hw C hC (x+y) z = mulLp w hw C hC x z+mulLp w hw C hC y z
    rw [h₁,h₂,h₃,h₄]
    exact mul_add _ _ _
  · intro c x
    apply Lp.ext
    filter_upwards [mulLp_coeff w hw C hC (c • x), mulLp_coeff w hw C hC x,
      Lp.coeFn_smul c x,Lp.coeFn_smul c (F x)]
      with z h₁ h₂ h₃ h₄
    change F (c • x) z = (c • F x) z
    rw [h₄]
    change mulLp w hw C hC (c • x) z = c * mulLp w hw C hC x z
    rw [h₁,h₂,h₃]
    change w z * (c*x z) = _
    ring

theorem mulOperator_coeff (w : α → ℂ) (hw : Measurable w) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ x, ‖w x‖ ≤ C) (u : Lp ℂ 2 μ) :
    (fun x => mulOperator w hw C hC₀ hC u x) =ᵐ[μ] (fun x => w x*u x) :=
  mulLp_coeff w hw C hC u

theorem mulOperator_norm_le (w : α → ℂ) (hw : Measurable w) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ x, ‖w x‖ ≤ C) :
    ‖(mulOperator w hw C hC₀ hC : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ C :=
  (mulOperator w hw C hC₀ hC).opNorm_le_bound hC₀ (mulLp_norm w hw C hC₀ hC)

theorem mulOperator_diff_le (w v : α → ℂ) (hw : Measurable w) (hv : Measurable v)
    (C D : ℝ) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D) (hC : ∀ x, ‖w x‖ ≤ C) (hD : ∀ x, ‖v x‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ x, ‖w x-v x‖ ≤ δ) :
    ‖((mulOperator w hw C hC₀ hC)-(mulOperator v hv D hD₀ hD) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ δ := by
  let F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulOperator w hw C hC₀ hC
  let G : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulOperator v hv D hD₀ hD
  let H : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulOperator (fun x => w x-v x) (hw.sub hv) δ hδ₀ hδ
  change ‖F-G‖ ≤ δ
  have he : F-G=H := by
    ext1 u
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (F u) (G u), mulOperator_coeff w hw C hC₀ hC u,
      mulOperator_coeff v hv D hD₀ hD u, mulOperator_coeff (fun x => w x-v x) (hw.sub hv) δ hδ₀ hδ u]
      with x h₀ h₁ h₂ h₃
    change (F u-G u) x = H u x
    rw [h₀]
    change mulOperator w hw C hC₀ hC u x - mulOperator v hv D hD₀ hD u x =
      mulOperator (fun x => w x-v x) (hw.sub hv) δ hδ₀ hδ u x
    rw [h₁,h₂,h₃]
    exact (sub_mul _ _ _).symm
  rw [he]
  exact mulOperator_norm_le _ _ _ _ _

def lineMultiplier (w : ℝ → ℂ) (hw : Measurable w)
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ x, ‖w x‖ ≤ C) : ComplexL2 →L[ℂ] ComplexL2 :=
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ)
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulOperator w hw C hC₀ hC).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

theorem lineMultiplier_diff_le (w v : ℝ → ℂ) (hw : Measurable w) (hv : Measurable v)
    (C D : ℝ) (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D) (hC : ∀ x, ‖w x‖ ≤ C) (hD : ∀ x, ‖v x‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ x, ‖w x-v x‖ ≤ δ) :
    ‖(lineMultiplier w hw C hC₀ hC)-(lineMultiplier v hv D hD₀ hD)‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ₀
  intro u
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ)
  change ‖F.symm (mulOperator w hw C hC₀ hC (F u)) -
    F.symm (mulOperator v hv D hD₀ hD (F u))‖ ≤ δ*‖u‖
  rw [← map_sub,F.symm.norm_map,← F.norm_map u]
  exact ((mulOperator w hw C hC₀ hC-mulOperator v hv D hD₀ hD).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (mulOperator_diff_le w v hw hv C D hC₀ hD₀ hC hD hδ₀ hδ) (norm_nonneg _))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
