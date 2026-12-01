import RadiiPolynomial.Examples.Marchal.Numbers

/-! The normalized rotating Marchal branch at the actual regenerated center. -/
namespace RadiiPolynomial.Examples.Marchal
open RadiiPolynomial.Examples.Marchal.Internal.Validation Metric RadiiPolynomial.Examples.Marchal.Internal.Geometry
noncomputable section

def BranchGoal : Prop :=
    ∃ x : ClosedState, dist x.val CenterInput.ambient < 1/10^6 ∧
      ‖x.val-CenterInput.ambient‖≤1/19500000 ∧
      fibrePoint Real.pi x.val=exactEndpointFibre ∧
      (∀ θ ψ, ‖fibrePoint θ x.val-fibrePoint ψ x.val‖ ≤
        ((3/500:ℝ)+20^2*‖CenterInput.ambient‖)*|Real.cos θ-Real.cos ψ|) ∧
      (∀ ω∈Set.Icc (0:ℝ) 1, ∃ θ:ℝ,frequency θ=ω ∧
        (573/500:ℝ)*(1-ω)≤amplitude x θ ∧
        RotatingFibre ω 1 (verticalScale x θ) (position x θ) (velocity x θ) (readReal x θ 9)) ∧
      FigureEightEndpoint x

end
end RadiiPolynomial.Examples.Marchal
