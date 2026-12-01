import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Bilinear
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphExistence
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The normalized residual for the two graph models, and the derivative
and variation bound for its composition with a bounded preconditioner. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

abbrev GraphBilinear := GraphState →L[ℝ] GraphState →L[ℝ] GraphState

/-- The normalization makes the linear multiplier scalar multiplication by
its constant sign, leaving the true lifted physical square. -/
def residual (s : ℝ) (B : GraphBilinear) (u : GraphState) : GraphState :=
  s • u + B u u

def residualDerivative (s : ℝ) (B : GraphBilinear) (u : GraphState) :
    GraphState →L[ℝ] GraphState :=
  s • ContinuousLinearMap.id ℝ GraphState + (B u + B.flip u)

set_option maxHeartbeats 2000000 in
theorem residual_hasFDerivAt (s : ℝ) (B : GraphBilinear) (u : GraphState) :
    HasFDerivAt (residual s B) (residualDerivative s B u) u := by
  have hI := hasFDerivAt_id (𝕜 := ℝ) u
  have hl : HasFDerivAt (fun z : GraphState => s • z) (s • ContinuousLinearMap.id ℝ GraphState) u :=
    (s • ContinuousLinearMap.id ℝ GraphState).hasFDerivAt
  have hq : HasFDerivAt (fun z : GraphState => B z z) (B u + B.flip u) u := by
    have h := B.hasFDerivAt_of_bilinear hI hI
    convert h using 1 <;> rfl
  exact hl.add hq

theorem residual_derivative_variation (s : ℝ) (B : GraphBilinear) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ u v, ‖B u v‖ ≤ K * ‖u‖ * ‖v‖) (u v : GraphState) :
    ‖residualDerivative s B u - residualDerivative s B v‖ ≤ 2*K*‖u-v‖ := by
  have hh : residualDerivative s B u - residualDerivative s B v = B (u-v) + B.flip (u-v) := by
    simp only [residualDerivative, map_sub]
    abel
  rw [hh]
  apply (B (u-v) + B.flip (u-v)).opNorm_le_bound (by positivity)
  intro z
  simp only [add_apply, flip_apply]
  calc
    _ ≤ ‖B (u-v) z‖+‖B z (u-v)‖ := norm_add_le _ _
    _ ≤ K*‖u-v‖*‖z‖+K*‖z‖*‖u-v‖ := add_le_add (hB _ _) (hB _ _)
    _ = _ := by ring

theorem preconditioned_residual_derivative (s : ℝ) (B : GraphBilinear)
    (A : GraphState →L[ℝ] GraphState) (u : GraphState) :
    HasFDerivAt (fun x => A (residual s B x)) (A.comp (residualDerivative s B u)) u :=
  A.hasFDerivAt.comp u (residual_hasFDerivAt s B u)

theorem preconditioned_residual_variation (s : ℝ) (B : GraphBilinear)
    (A : GraphState →L[ℝ] GraphState) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ u v, ‖B u v‖ ≤ K * ‖u‖ * ‖v‖) (u v : GraphState) :
    ‖A.comp (residualDerivative s B u) - A.comp (residualDerivative s B v)‖ ≤
      (2*‖A‖*K)*‖u-v‖ := by
  rw [← ContinuousLinearMap.comp_sub]
  calc
    _ ≤ ‖A‖ * ‖residualDerivative s B u - residualDerivative s B v‖ := opNorm_comp_le _ _
    _ ≤ ‖A‖ * (2*K*‖u-v‖) :=
      mul_le_mul_of_nonneg_left (residual_derivative_variation s B hK hB u v) A.opNorm_nonneg
    _ = _ := by ring

private theorem residual_encodes (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (s : ℝ) (hs : ∀ q, whithamSymbol m.surfaceTension q - m.speed =
      s * |whithamSymbol m.surfaceTension q - m.speed|) :
    EncodesFourierResidual m (residual s (graphProductCLM m hm hν)) := by
  intro u
  let B := graphProductCLM m hm hν
  filter_upwards [graph_coeff_add (s•u) (B u u), graph_coeff_smul s u,
    graphProductCLM_fourier m hm hν u u] with ξ h₁ h₂ h₃
  change ((↑(((s•u + B u u).1 : ℝ → ℝ) ξ)) : ℂ) =
    (lift m.lift ξ : ℂ)*fourierResidual m u ξ
  rw [h₁, h₂, h₃, ← graphSpectrum_weighted m u ξ]
  dsimp only [lifted, lift, fourierResidual, GraphModel.weight, graphWeight]
  have hsign := congrArg Complex.ofReal (hs (2*Real.pi*ξ))
  rw [hsign]
  push_cast
  simp only [pow_two]
  ring

def gravity_residual : GraphState → GraphState := residual (-1) gravity_product
def capillary_residual : GraphState → GraphState := residual 1 capillary_product

theorem gravity_residual_encodes : EncodesFourierResidual gravityModel gravity_residual := by
  apply residual_encodes gravityModel gravity_hasSymbolGap gravity_lift_lower (-1)
  intro q
  change whithamSymbol 0 q - 11/10 = -1 * |whithamSymbol 0 q - 11/10|
  rw [abs_of_nonpos (by linarith [gravity_symbol_le q])]
  ring

theorem capillary_residual_encodes : EncodesFourierResidual capillaryModel capillary_residual := by
  apply residual_encodes capillaryModel capillary_hasSymbolGap capillary_lift_lower 1
  intro q
  change whithamSymbol 3 q - 4/5 = 1 * |whithamSymbol 3 q - 4/5|
  rw [abs_of_nonneg (by linarith [capillary_symbol_ge q]), one_mul]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
