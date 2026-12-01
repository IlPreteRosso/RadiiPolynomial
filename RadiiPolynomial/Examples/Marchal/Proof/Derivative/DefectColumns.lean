import RadiiPolynomial.Examples.Marchal.Proof.Derivative.BranchFromDefect
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailAtoms

/-! A weighted bound on the projected ambient atoms bounds the actual
closed-state centre defect. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem ambient_decompose (x : Ambient) :
    (∑ j : Fin 10, injectL j (x j))=x := by
  ext i
  have h := gatherRows_apply rowProject x i
  unfold gatherRows at h
  have hrow (j : Fin 10) : rowProject j x=x j := rfl
  simpa only [sum_apply,ContinuousLinearMap.comp_apply,hrow] using h

theorem norm_by_ambient_atoms (T : Ambient →L[ℂ] Ambient) (z : ℝ) (hz : 0≤z)
    (h : ∀ j : Fin 10, ∀ p : ℤ×ℤ,
      ‖T (injectL j (single p (1:ℂ) : Family))‖≤z*timeWeight p.1) :
    ‖T‖≤z := by
  have hcol (j : Fin 10) : ‖T.comp (injectL j)‖≤z :=
    lp_norm_le_of_atoms _ z hz (fun p => h j p)
  apply ContinuousLinearMap.opNorm_le_bound _ hz
  intro x
  conv_lhs => rw [←ambient_decompose x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [sumNorm x,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (T.comp (injectL j)).le_of_opNorm_le (hcol j) (x j)

def ambientCentreDefect : Ambient →L[ℂ] Ambient :=
  ContinuousLinearMap.id ℂ Ambient-stepDerivative regeneratedAmbient

theorem closedCentreDefect_projection :
    ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter =
      stateProjection.comp (ambientCentreDefect.comp stateInclusion) := by
  apply ContinuousLinearMap.ext
  intro s
  simp only [sub_apply,ContinuousLinearMap.id_apply,closedDerivative,
    ContinuousLinearMap.comp_apply,ambientCentreDefect]
  have hi : stateInclusion s=s.val := rfl
  have hc : regeneratedCenter.val=regeneratedAmbient := rfl
  rw [hi,hc,map_sub,stateProjection_fix]

theorem norm_closedCentreDefect_le (z : ℝ) (hz : 0≤z)
    (hn : ‖ambientCentreDefect.comp ambientProjection‖≤z) :
    ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖≤z := by
  have hp : ambientProjection.comp stateInclusion=stateInclusion := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply]
    have hIncl : stateInclusion x=x.val := rfl
    rw [hIncl]
    have he := congrArg (fun y : ClosedState => y.val) (stateProjection_fix x)
    change ambientProjection x.val=x.val at he
    exact he
  have he : ambientCentreDefect.comp stateInclusion =
      (ambientCentreDefect.comp ambientProjection).comp stateInclusion := by
    rw [ContinuousLinearMap.comp_assoc,hp]
  rw [closedCentreDefect_projection,he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hComp : ‖(ambientCentreDefect.comp ambientProjection).comp stateInclusion‖≤z := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simpa only [mul_one] using mul_le_mul hn norm_inclusion_le (norm_nonneg stateInclusion) hz
  simpa only [one_mul] using mul_le_mul norm_stateProjection_le hComp
    (norm_nonneg ((ambientCentreDefect.comp ambientProjection).comp stateInclusion)) zero_le_one

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
