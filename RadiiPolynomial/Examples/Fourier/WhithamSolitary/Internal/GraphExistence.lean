import RadiiPolynomial.Core.Theorem
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Equation
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.GraphState
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Regenerated

/-!
Transport a validated preconditioned zero on the real even graph carrier
to the Fourier equation of the actual realized wave. The graph residual,
its Fourier realization identity, and the operator inequalities are
fields of the certificate.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The graph residual is the lifted, unpreconditioned Fourier residual. -/
def EncodesFourierResidual (m : GraphModel) (F : GraphState → GraphState) : Prop :=
  ∀ u : GraphState, ∀ᵐ ξ ∂volume, ((((F u).1 : SpectralL2) ξ : ℝ) : ℂ) =
    (↑((1+m.lift*(2*Real.pi*ξ)^2 : ℝ)) : ℂ) * fourierResidual m u ξ

theorem graphResidual_zero_iff (m : GraphModel) {F : GraphState → GraphState}
    (hF : EncodesFourierResidual m F) (u : GraphState) :
    F u = 0 ↔ solvesFourier m u := by
  have hlift (ξ : ℝ) : (↑((1+m.lift*(2*Real.pi*ξ)^2 : ℝ)) : ℂ) ≠ 0 := by
    intro hzero
    have hz : 1+m.lift*(2*Real.pi*ξ)^2 = 0 := by exact_mod_cast hzero
    have hp := m.weight_pos ξ
    simp [GraphModel.weight, graphWeight, hz] at hp
  constructor
  · intro hz
    have h0 : ∀ᵐ ξ ∂volume, ((0 : SpectralL2) ξ) = 0 :=
      Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)
    filter_upwards [hF u, h0] with ξ he hξ
    rw [hz] at he
    change (((0 : SpectralL2) ξ : ℝ) : ℂ) = _ at he
    rw [hξ, Complex.ofReal_zero] at he
    exact (mul_eq_zero.1 he.symm).resolve_left (hlift ξ)
  · intro hz
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hF u, hz, Lp.coeFn_zero ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)] with ξ he hξ h0
    rw [hξ, mul_zero] at he
    exact h0.symm ▸ (by exact_mod_cast he)

/-- Certificate data on the actual complete graph coordinate space.
The center identity keeps the real-line zero extension and the finite candidate linked. -/
structure WaveCertificate (m : GraphModel) (w : WaveData) (budget : RadiusBudget) where
  center : GraphState
  center_realize : graphRealize m center = w.center
  residual : GraphState → GraphState
  encodes : EncodesFourierResidual m residual
  preconditioner : GraphState →L[ℝ] GraphState
  detects : Function.Injective preconditioner
  derivative : GraphState → GraphState →L[ℝ] GraphState
  hasDerivative : ∀ x ∈ ball center (budget.radius : ℝ),
    HasFDerivWithinAt (fun u => preconditioner (residual u)) (derivative x)
      (ball center (budget.radius : ℝ)) x
  residualBound : ‖preconditioner (residual center)‖ ≤ (budget.residual : ℝ)
  defectBound :
    ‖ContinuousLinearMap.id ℝ GraphState - derivative center‖ ≤ (budget.derivativeDefect : ℝ)
  variationBound : ∀ x ∈ ball center (budget.radius : ℝ),
    ‖derivative x - derivative center‖ ≤ (budget.derivativeVariation : ℝ) * ‖x-center‖

theorem exists_graph_wave {m : GraphModel} {w : WaveData} {b : RadiusBudget}
    (D : WaveCertificate m w b)
    (hr : 0 < b.radius) (hK : 0 ≤ b.derivativeVariation) (hpass : b.passes) :
    ∃ u ∈ ball D.center (b.radius : ℝ),
      solvesFourier m u ∧
      (∀ z ∈ ball D.center (b.radius : ℝ), solvesFourier m z → z = u) ∧
      ∀ x : ℝ, |graphRealize m u x - w.center x| ≤ (2/m.gap)*(b.radius : ℝ) := by
  have h1 : (b.residual : ℝ) + (b.derivativeDefect : ℝ) * (b.radius : ℝ) +
      (b.derivativeVariation : ℝ)*(b.radius : ℝ)^2/2 < (b.radius : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).2 hpass.1
    push_cast at h
    exact h
  have h2 : (b.derivativeDefect : ℝ) + (b.derivativeVariation : ℝ)*(b.radius : ℝ) < 1 := by
    have h := Rat.cast_lt (K := ℝ).2 hpass.2
    push_cast at h
    exact h
  obtain ⟨u, hu, hu0, _, hone⟩ := exists_zero_of_radial_derivative
    (Rat.cast_pos.2 hr) (Rat.cast_nonneg.2 hK) D.hasDerivative D.residualBound D.defectBound
    D.variationBound h1 h2
  have hzero : D.residual u = 0 := D.detects (by simpa using hu0)
  refine ⟨u, hu, (graphResidual_zero_iff m D.encodes u).1 hzero, ?_, ?_⟩
  · intro z hz hsource
    have hz0 := (graphResidual_zero_iff m D.encodes z).2 hsource
    exact hone z (ball_subset_closedBall hz) (D.hasDerivative z hz).continuousWithinAt
      (by simp [hz0])
  · intro x
    have hobs := abs_graphRealize_sub_le m u D.center x
    rw [D.center_realize] at hobs
    have hn : ‖u - D.center‖ ≤ (b.radius : ℝ) := by
      simpa only [mem_closedBall, dist_eq_norm] using ball_subset_closedBall hu
    exact hobs.trans (mul_le_mul_of_nonneg_left hn (div_nonneg (by norm_num) m.gap_pos.le))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
