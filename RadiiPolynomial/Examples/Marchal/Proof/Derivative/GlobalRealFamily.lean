import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalConjugateFamily
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RealizedReality
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RootDistance

/-! Reality and the sharper error enclosure of the verified family. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual Metric

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem global_real_coefficient_family :
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      ‖x-regeneratedCenter‖ ≤ 1/19500000 ∧
      (∀ j p, rawResidual (fun i => x.val i) j p=0) ∧
      ∀ j θ t, (scalarRealization θ t (x.val j)).im=0 := by
  obtain ⟨x,hx,hErr,hRaw,hC⟩ := global_conjugate_coefficient_family
  refine ⟨x,hx,hErr,hRaw,?_⟩
  intro j θ t
  have hJ : familyConj (x.val j)=x.val j :=
    congrArg (fun z : ClosedState => z.val j) hC
  exact scalarRealization_im_zero θ t (x.val j) hJ

end RadiiPolynomial.Examples.Marchal.Internal.Validation
