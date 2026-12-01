import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GlobalRawFamily
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawReality
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RootDistance

/-! The verified raw coefficient family is fixed by conjugate reflection. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual Metric

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem global_conjugate_coefficient_family :
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      ‖x-regeneratedCenter‖ ≤ 1/19500000 ∧
      (∀ j p, rawResidual (fun i => x.val i) j p=0) ∧ conjState x=x := by
  obtain ⟨x,hx,hRaw,hUnique⟩ := global_raw_coefficient_branch
  have hJ := zero_family_real x hx hUnique hRaw
  have hStep := validatedStep_of_raw_zero x hRaw
  exact ⟨x,hx,norm_root_error actual_centre_defect x hx hStep,hRaw,hJ⟩

end RadiiPolynomial.Examples.Marchal.Internal.Validation
