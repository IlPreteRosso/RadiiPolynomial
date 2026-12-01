import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadInputRowError
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadGridBudget

/-! The actual unrounded head direction is within the exact compact
grid error of the checked input table. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem norm_checkedDerivativeInput_error
    (s count : ℕ) (text : String)
    (hInput : inputWitnessCheck (groupsInWindow s count) s count text=true)
    (c : ℕ) (hc : c<count) (q : Fin nearColumnCount) (hq : q.val=s+c)
    (hRef : HeadNumeratorReflection q) :
    ‖compress (rawHeadColumn q)-decodeDerivativeInput (derivativeCell (readShard s count text) c)‖ ≤
      3/10^8 := by
  apply norm_head_error_of_rows
  intro i
  rw [headColumn_compact_profile _ hRef]
  change ‖(realHeadWeight i:ℂ) • paramSynth 100 (fun n => integerDecode (headNumerator q i n)) -
      (realHeadWeight i:ℂ) • pDecoded (derivativeCell (readShard s count text) c i) 100 returnGrid‖ ≤ _
  rw [←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (realHeadWeight_pos i)]
  exact mul_le_mul_of_nonneg_left
    (norm_decoded_derivativeCell_error s count text hInput c hc q hq i)
    (realHeadWeight_pos i).le

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
