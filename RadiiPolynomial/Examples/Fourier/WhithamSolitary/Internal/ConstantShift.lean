import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellMaps

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

theorem lineMultiplier_sub_const (w : ℝ → ℂ) (c : ℂ) (hw : Measurable w)
    (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖≤W)
    (A : ℝ) (hA₀ : 0 ≤ A) (hA : ∀ x, ‖w x-c‖≤A) (u : ComplexL2) :
    lineMultiplier (fun x => w x-c) (hw.sub measurable_const) A hA₀ hA u =
      lineMultiplier w hw W hW₀ hW u - c • u := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let U := F u
  let M : ComplexL2 →L[ℂ] ComplexL2 := mulOperator w hw W hW₀ hW
  let N : ComplexL2 →L[ℂ] ComplexL2 := mulOperator (fun x => w x-c) (hw.sub measurable_const) A hA₀ hA
  change F.symm (N U) = F.symm (M U)-c • u
  apply F.injective
  rw [F.apply_symm_apply,map_sub,map_smul,F.apply_symm_apply]
  apply Lp.ext
  filter_upwards [mulOperator_coeff w hw W hW₀ hW U,
    mulOperator_coeff (fun x => w x-c) (hw.sub measurable_const) A hA₀ hA U,
    Lp.coeFn_sub (M U) (c • U), Lp.coeFn_smul c U] with x h₁ h₂ h₃ h₄
  change N U x = (M U-c • U) x
  rw [h₃]
  change N U x = M U x-(c • U) x
  rw [h₄]
  change N U x = M U x-c*U x
  rw [h₁,h₂,sub_mul]

theorem periodicMultiplier_sub_const {T : ℝ} [Fact (0 < T)]
    (w : ℤ → ℂ) (c : ℂ)
    (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖≤W)
    (A : ℝ) (hA₀ : 0 ≤ A) (hA : ∀ x, ‖w x-c‖≤A) (u : CircleL2 (T:=T)) :
    periodicMultiplier (fun x => w x-c) A hA₀ hA u = periodicMultiplier w W hW₀ hW u-c • u := by
  let R := (@AddCircle.fourierBasis T _).repr
  let U := R u
  let M := diagonalOperator w W hW₀ hW
  let N := diagonalOperator (fun x => w x-c) A hA₀ hA
  change R.symm (N U) = R.symm (M U)-c • u
  apply R.injective
  rw [R.apply_symm_apply,map_sub,map_smul,R.apply_symm_apply]
  ext j
  change diagonalOperator (fun x => w x-c) A hA₀ hA U j =
    diagonalOperator w W hW₀ hW U j - c*U j
  rw [diagonalOperator_coeff,diagonalOperator_coeff,sub_mul]

variable (d : ℝ) [hd : Fact (0 < d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

theorem cellAt_sub_const (w : ℝ → ℂ) (c : ℂ)
    (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖≤W)
    (A : ℝ) (hA₀ : 0 ≤ A) (hA : ∀ x, ‖w x-c‖≤A) (u : ComplexL2) :
    cellAt d (fun x => w x-c) A hA₀ hA u =
      cellAt d w W hW₀ hW u-c • extendCell d (restrictToCell d u) := by
  unfold cellAt
  rw [periodicMultiplier_sub_const (fun k : ℤ => w ((k:ℝ)/(2*d))) c W hW₀ (fun k => hW _)
    A hA₀ (fun k => hA _), extendCell_sub, extendCell_smul]

theorem windowed_difference_sub_const (w : ℝ → ℂ) (c : ℂ) (hw : Measurable w)
    (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖≤W)
    (A : ℝ) (hA₀ : 0 ≤ A) (hA : ∀ x, ‖w x-c‖≤A)
    (v : ℝ → ℂ) (hv : Measurable v) (V : ℝ) (hV₀ : 0 ≤ V) (hV : ∀ x, ‖v x‖≤V)
    (u : ComplexL2) :
    windowMult d v hv V hV₀ hV
      (lineMultiplier (fun x => w x-c) (hw.sub measurable_const) A hA₀ hA u -
        cellAt d (fun x => w x-c) A hA₀ hA u) =
    windowMult d v hv V hV₀ hV (lineMultiplier w hw W hW₀ hW u-cellAt d w W hW₀ hW u) := by
  rw [lineMultiplier_sub_const w c hw W hW₀ hW A hA₀ hA u,cellAt_sub_const d w c W hW₀ hW A hA₀ hA u]
  simp only [map_sub,map_smul,windowMult_extend_restrict]
  abel

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
