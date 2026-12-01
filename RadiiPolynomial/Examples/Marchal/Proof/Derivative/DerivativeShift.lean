import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReturnShift
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DerivativeTerms
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RoundedStepDerivative

/-! Parameter Laurent modes act on the complete derivative at the fixed
centre. The observation maps and the archive respect this action. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem norm_ambientShift_le (n : ℤ) : ‖ambientShift n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,sumNorm,sumNorm x]
  apply Finset.sum_le_sum
  intro i _
  rw [ambientShift_coord]
  simpa only [one_mul] using
    (parameterShift n).le_of_opNorm_le (norm_parameterShift_le n) (x i)

theorem shift_factorLinear (f : Factor) (v : Ambient) (n : ℤ) :
    factorLinear roundedDelta f (ambientShift n v) =
      parameterShift n (factorLinear roundedDelta f v) := by
  have hRow (j : Fin 10) : rowProject j (ambientShift n v)=parameterShift n (rowProject j v) :=
    ambientShift_coord n v j
  cases f with
  | frequency => simp [factorLinear]
  | state j => exact hRow j
  | reflected j =>
    change timeReflect (rowProject j (ambientShift n v))=
      parameterShift n (timeReflect (rowProject j v))
    rw [hRow,parameterShift_commute_reflect]
  | delay s j =>
    change roundedDelta s (rowProject j (ambientShift n v))=
      parameterShift n (roundedDelta s (rowProject j v))
    rw [hRow]
    exact parameterShift_commute_diag (roundedSymbol s) 2 (roundedSymbol_le s) _ _

theorem shift_observation (s : Observation) (f : Family) (n : ℤ) :
    observationLinear s (parameterShift n f)=parameterShift n (observationLinear s f) := by
  cases s with
  | identity => rfl
  | atZero => exact parameterShift_commute_zero f n
  | average =>
    exact parameterShift_commute_diag (fun k => if k=0 then 1 else 0) 1
      (fun k => by split_ifs <;> simp) f n

theorem shift_term (t : SignedTerm) (x v : Ambient) (n : ℤ) :
    termAction roundedDelta x (ambientShift n v) t =
      parameterShift n (termAction roundedDelta x v t) := by
  unfold termAction
  rw [shift_factorLinear,map_smul,mul_comm (parameterShift n _),
    parameterShift_commute_multiplier,shift_observation,
    mul_comm (factorsValue roundedDelta x t.otherFactors)]

theorem shift_lower (x v : Ambient) (i : Fin 10) (n : ℤ) :
    lowerWordsDerivative roundedDelta x i (ambientShift n v) =
      parameterShift n (lowerWordsDerivative roundedDelta x i v) := by
  rw [lowerWordsDerivative_expanded,lowerWordsDerivative_expanded,map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  exact shift_term t x v n

theorem shift_truncation (v : Ambient) (i : Fin 10) (n : ℤ) :
    truncationCLM i (ambientShift n v) = parameterShift n (truncationCLM i v) := by
  have h (j : Fin 10) :
      finiteDeriv (rowProject j (ambientShift n v)) = parameterShift n (finiteDeriv (rowProject j v)) := by
    change finiteDeriv (ambientShift n v j)=parameterShift n (finiteDeriv (v j))
    rw [ambientShift_coord]
    exact parameterShift_commute_diag derivSymbol 70 derivSymbol_le _ _
  fin_cases i <;> simp [truncationCLM,h]

theorem shift_roundedRaw (v : Ambient) (n : ℤ) :
    roundedRawDerivative (ambientShift n v)=ambientShift n (roundedRawDerivative v) := by
  ext i
  rw [ambientShift_coord]
  simp only [roundedRawDerivative,gatherRows_apply,add_apply,map_add,shift_truncation,shift_lower]

theorem shift_high (v : Ambient) (n : ℤ) : highCLM (ambientShift n v)=ambientShift n (highCLM v) := by
  rw [highCLM_apply,highCLM_apply]
  ext i
  rw [ambientShift_coord]
  by_cases h : i.val<3
  · simp [highInput,h]
  · change (if i.val<3 then (0:Family) else highProject (ambientShift n v i)) =
      parameterShift n (if i.val<3 then (0:Family) else highProject (v i))
    rw [ite_eq_right h,ite_eq_right h,ambientShift_coord]
    exact parameterShift_commute_diag (fun k => if 70<k.natAbs then 1 else 0) 1
      (fun k => by split_ifs <;> simp) _ _

theorem shift_roundedDefect (v : Ambient) (n : ℤ) :
    roundedDefect (ambientShift n v)=ambientShift n (roundedDefect v) := by
  simp only [roundedDefect,roundedStepDerivative,sub_apply,add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,shift_high,shift_roundedRaw,sourceReturnShift,map_sub,map_add]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
