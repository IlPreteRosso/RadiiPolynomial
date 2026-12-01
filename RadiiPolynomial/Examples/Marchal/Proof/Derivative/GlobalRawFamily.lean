import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FullDefectCertificate
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawStepEquivalence

/-! The verified coefficient family through the regenerated centre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual Metric

theorem global_raw_coefficient_branch :
    ∃ x ∈ ball regeneratedCenter (1/10^6),
      (∀ j p, rawResidual (fun i => x.val i) j p=0) ∧
      ∀ y ∈ closedBall regeneratedCenter (1/10^6),
        (∀ j p, rawResidual (fun i => y.val i) j p=0) → y=x :=
  coefficientRawBranch_of_defect actual_centre_defect

end RadiiPolynomial.Examples.Marchal.Internal.Validation
