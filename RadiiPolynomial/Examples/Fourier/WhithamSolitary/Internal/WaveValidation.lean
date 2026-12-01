import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Pinned
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Residual
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CenterMembership

noncomputable section
open Metric ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def gravityGraphCenter : GraphState := Classical.choose gravity_has_graph_center

theorem gravityGraphCenter_realize : graphRealize gravityModel gravityGraphCenter = gravity.center :=
  Classical.choose_spec gravity_has_graph_center

def capillaryGraphCenter : GraphState := Classical.choose capillary_has_graph_center

theorem capillaryGraphCenter_realize : graphRealize capillaryModel capillaryGraphCenter = capillary.center :=
  Classical.choose_spec capillary_has_graph_center

/-- Assemble a radial certificate for the concrete graph residual and
concrete preconditioner. Only operator inequalities reach this boundary. -/
def waveCertificateOfBounds (m : GraphModel) (p : WaveData) (b : RadiusBudget)
    (c : GraphState) (hc : graphRealize m c = p.center)
    (s : ℝ) (B : GraphBilinear) (hF : EncodesFourierResidual m (residual s B))
    (A : GraphState →L[ℝ] GraphState) (hA : Function.Injective A)
    (κ : ℝ) (hκ : 0 ≤ κ) (hB : ∀ u v : GraphState, ‖B u v‖ ≤ κ*‖u‖*‖v‖)
    (hY : ‖A (residual s B c)‖ ≤ (b.residual : ℝ))
    (hZ : ‖ContinuousLinearMap.id ℝ GraphState - A.comp (residualDerivative s B c)‖ ≤
      (b.derivativeDefect : ℝ))
    (hK : 2*‖A‖*κ ≤ (b.derivativeVariation : ℝ)) : WaveCertificate m p b where
  center := c
  center_realize := hc
  residual := residual s B
  encodes := hF
  preconditioner := A
  detects := hA
  derivative x := A.comp (residualDerivative s B x)
  hasDerivative x _ := (preconditioned_residual_derivative s B A x).hasFDerivWithinAt
  residualBound := hY
  defectBound := hZ
  variationBound x _ := (preconditioned_residual_variation s B A hκ hB x c).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
