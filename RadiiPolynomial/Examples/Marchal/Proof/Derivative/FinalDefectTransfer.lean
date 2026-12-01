import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DefectColumns
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RoundedStepDerivative

/-! Transfer the rounded derivative estimate to the literal centre
defect and feed it to the existing radial theorem. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial Metric

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

theorem norm_ambientProjection_le : ‖ambientProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  exact stateProjection.le_of_opNorm_le norm_stateProjection_le v

theorem centreDefect_transfer (h : ‖roundedDefect.comp ambientProjection‖ ≤ 699/1000) :
    ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10 := by
  apply norm_closedCentreDefect_le (7/10) (by norm_num)
  let E := stepDerivative regeneratedAmbient-roundedStepDerivative
  have hs : ambientCentreDefect.comp ambientProjection =
      roundedDefect.comp ambientProjection-E.comp ambientProjection := by
    unfold E roundedDefect ambientCentreDefect
    rw [←ContinuousLinearMap.sub_comp]
    congr 1
    abel
  rw [hs]
  have hE : ‖E.comp ambientProjection‖ ≤ 1/10^12 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul phaseStepError norm_ambientProjection_le (norm_nonneg ambientProjection)
        (by norm_num)).trans_eq (mul_one _))
  exact (norm_sub_le _ _).trans ((add_le_add h hE).trans (by norm_num))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
