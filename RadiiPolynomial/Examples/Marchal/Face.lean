import RadiiPolynomial.Examples.Marchal.Proof.Geometry.FigureEight
import RadiiPolynomial.Examples.Marchal.Problem
import RadiiPolynomial.Examples.Marchal.Proof.Center.InputAgreement

namespace RadiiPolynomial.Examples.Marchal

open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Center Metric RadiiPolynomial.Examples.Marchal.Internal.Geometry

/-- The ambient marked ball is the author's closed-state ball. -/
theorem branchGoal_iff_author :
    BranchGoal ↔
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      ‖x-regeneratedCenter‖≤1/19500000 ∧
      fibrePoint Real.pi x.val=exactEndpointFibre ∧
      (∀ θ ψ, ‖fibrePoint θ x.val-fibrePoint ψ x.val‖ ≤
        ((3/500:ℝ)+20^2*‖regeneratedCenter‖)*|Real.cos θ-Real.cos ψ|) ∧
      (∀ ω∈Set.Icc (0:ℝ) 1, ∃ θ:ℝ,frequency θ=ω ∧
        (573/500:ℝ)*(1-ω)≤amplitude x θ ∧
        RotatingFibre ω 1 (verticalScale x θ) (position x θ) (velocity x θ) (readReal x θ 9)) ∧
      FigureEightEndpoint x := by
  rw [BranchGoal, CenterInput.ambient_eq_proof]
  exact Iff.rfl

/-- The normalized physical Marchal branch with its marked endpoints. -/
theorem triangle_to_figure_eight : BranchGoal :=
  branchGoal_iff_author.mpr RadiiPolynomial.Examples.Marchal.Internal.Geometry.triangle_to_figure_eight

end RadiiPolynomial.Examples.Marchal
