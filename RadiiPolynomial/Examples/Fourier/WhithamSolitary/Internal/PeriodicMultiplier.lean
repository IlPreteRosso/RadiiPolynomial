import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The periodic counterpart of bounded multiplication in spectral
coordinates. It is built through Mathlib's Fourier basis. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

abbrev SeriesL2 := lp (fun _ : ℤ => ℂ) 2

private theorem diag_mem (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) (u : SeriesL2) :
    Memℓp (fun i => w i*u i) 2 := by
  apply (lp.memℓp (C • u)).mono'
  intro i
  rw [norm_mul,FunLike.coe_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC₀]
  exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)

def diagonalLp (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) (u : SeriesL2) : SeriesL2 :=
  ⟨fun i => w i*u i,diag_mem w C hC₀ hC u⟩

theorem diagonalLp_norm_le (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) (u : SeriesL2) :
    ‖diagonalLp w C hC₀ hC u‖ ≤ C*‖u‖ := by
  calc
    _ ≤ ‖C • u‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC₀]
      exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC₀]

def diagonalOperator (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) : SeriesL2 →L[ℂ] SeriesL2 :=
  ({ toFun := diagonalLp w C hC₀ hC
     map_add' := fun u v => by ext i; change w i*(u i+v i)=w i*u i+w i*v i; ring
     map_smul' := fun c u => by ext i; change w i*(c*u i)=c*(w i*u i); ring } :
        SeriesL2 →ₗ[ℂ] SeriesL2).mkContinuous C (diagonalLp_norm_le w C hC₀ hC)

theorem diagonalOperator_coeff (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) (u : SeriesL2) (i : ℤ) :
    diagonalOperator w C hC₀ hC u i = w i*u i := rfl

theorem diagonalOperator_diff_le (w v : ℤ → ℂ) (C D : ℝ) (hC₀ : 0 ≤ C)
    (hD₀ : 0 ≤ D) (hC : ∀ i, ‖w i‖ ≤ C) (hD : ∀ i, ‖v i‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ i, ‖w i-v i‖ ≤ δ) :
    ‖diagonalOperator w C hC₀ hC-diagonalOperator v D hD₀ hD‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ₀
  intro u
  have h : (diagonalOperator w C hC₀ hC-diagonalOperator v D hD₀ hD) u =
      diagonalLp (fun i => w i-v i) δ hδ₀ hδ u := by
    ext i
    change w i*u i-v i*u i = (w i-v i)*u i
    ring
  rw [h]
  exact diagonalLp_norm_le _ _ _ _ _

variable {T : ℝ} [Fact (0 < T)]

abbrev CircleL2 := Lp ℂ 2 (@AddCircle.haarAddCircle T _)

def periodicMultiplier (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) : CircleL2 (T:=T) →L[ℂ] CircleL2 (T:=T) :=
  let R := (@AddCircle.fourierBasis T _).repr
  R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonalOperator w C hC₀ hC).comp R.toContinuousLinearEquiv.toContinuousLinearMap)

theorem periodicMultiplier_coeff (w : ℤ → ℂ) (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) (u : CircleL2 (T:=T)) (i : ℤ) :
    AddCircle.fourierCoeff (periodicMultiplier w C hC₀ hC u) i =
      w i*AddCircle.fourierCoeff u i := by
  let R := (@AddCircle.fourierBasis T _).repr
  rw [← AddCircle.fourierBasis_repr, ← AddCircle.fourierBasis_repr]
  change R (R.symm (diagonalOperator w C hC₀ hC (R u))) i = w i*R u i
  rw [R.apply_symm_apply,diagonalOperator_coeff]

theorem periodicMultiplier_diff_le (w v : ℤ → ℂ) (C D : ℝ) (hC₀ : 0 ≤ C)
    (hD₀ : 0 ≤ D) (hC : ∀ i, ‖w i‖ ≤ C) (hD : ∀ i, ‖v i‖ ≤ D)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ i, ‖w i-v i‖ ≤ δ) :
    ‖(periodicMultiplier (T:=T) w C hC₀ hC)-(periodicMultiplier v D hD₀ hD)‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ₀
  intro u
  let R := (@AddCircle.fourierBasis T _).repr
  change ‖R.symm (diagonalOperator w C hC₀ hC (R u))-
    R.symm (diagonalOperator v D hD₀ hD (R u))‖ ≤ δ*‖u‖
  rw [← map_sub,R.symm.norm_map,← R.norm_map u]
  exact ((diagonalOperator w C hC₀ hC-diagonalOperator v D hD₀ hD).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (diagonalOperator_diff_le w v C D hC₀ hD₀ hC hD hδ₀ hδ) (norm_nonneg _))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
