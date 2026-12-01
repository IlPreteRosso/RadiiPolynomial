import RadiiPolynomial.Examples.Marchal.Proof.Derivative.WordVariation

/-! The dyadic delay substitution changes the derivative only by a
controlled operator-norm amount on the regenerated centre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

local instance : NormalizedWeight (prodWeight timeWeight parameterWeight) where
  weight_zero := by simp [prodWeight,timeWeight,parameterWeight,unitWeight]

theorem center_norm_le_thirty : ‖regeneratedAmbient‖≤30 := by
  rw [sumNorm]
  refine (Finset.sum_le_sum fun j _ => norm_regenerated_le_three j).trans ?_
  norm_num

theorem factorPhase_error (f : Factor) :
    ‖factorLinear exactDelta f-factorLinear roundedDelta f‖≤delayError := by
  cases f with
  | state j => simp [factorLinear,delayError_nonneg]
  | reflected j => simp [factorLinear,delayError_nonneg]
  | frequency => simp [factorLinear,delayError_nonneg]
  | delay s j =>
    have h : factorLinear exactDelta (.delay s j)-factorLinear roundedDelta (.delay s j) =
        (exactDelta s-roundedDelta s).comp (rowProject j) := by ext h; rfl
    rw [h]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_delta_diff_le s) (norm_rowProject_le j) (norm_nonneg _) delayError_nonneg).trans_eq
        (mul_one _))

theorem factorRoundSlope_norm (f : Factor) : ‖factorLinear roundedDelta f‖≤2 := by
  cases f with
  | state j => exact (norm_rowProject_le j).trans (by norm_num)
  | frequency => simp [factorLinear]
  | delay s j =>
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_roundedDelta_le s) (norm_rowProject_le j) (norm_nonneg _) (by norm_num)).trans_eq
        (mul_one _))
  | reflected j =>
    have hr : ‖timeReflect.toContinuousLinearMap‖≤1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro f
      rw [one_mul]
      exact norm_reflect_le f
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hr (norm_rowProject_le j) (norm_nonneg _) zero_le_one).trans (by norm_num))

theorem factorExactSlope_norm (f : Factor) : ‖factorLinear exactDelta f‖≤2 := by
  refine (factorSlope_norm f).trans ?_
  cases f <;> norm_num [primitiveBudget]

theorem factorValue_six (D : PhaseFamily) (hD : ∀ s, ‖D s‖≤2) (f : Factor) :
    ‖factorValue D f regeneratedAmbient‖≤6 := by
  cases f with
  | state j =>
    change ‖regenerated j+0‖≤6
    rw [add_zero]
    exact (norm_regenerated_le_three j).trans (by norm_num)
  | reflected j =>
    change ‖timeReflect (regenerated j)+0‖≤6
    rw [add_zero]
    exact ((norm_reflect_le _).trans (norm_regenerated_le_three j)).trans (by norm_num)
  | frequency =>
    change ‖0+RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega‖≤6
    rw [zero_add]
    exact norm_omega_le.trans (by norm_num)
  | delay s j =>
    change ‖D s (regenerated j)+0‖≤6
    rw [add_zero]
    exact (((D s).le_of_opNorm_le (hD s) _).trans
      (mul_le_mul_of_nonneg_left (norm_regenerated_le_three j) (by norm_num))).trans (by norm_num)

def phaseProductBudget : List Factor → VariationBudget
  | [] => ⟨1,0,0⟩
  | _::l => (⟨6,30,1⟩ : VariationBudget).mul (phaseProductBudget l)

theorem phaseFactorPair (f : Factor) (v : Ambient) :
    LinearizedPair (factorValue exactDelta f regeneratedAmbient)
      (factorValue roundedDelta f regeneratedAmbient)
      (factorLinear exactDelta f v) (factorLinear roundedDelta f v)
      delayError ‖v‖ 6 30 1 := by
  have hV : factorValue exactDelta f regeneratedAmbient -
      factorValue roundedDelta f regeneratedAmbient =
      (factorLinear exactDelta f-factorLinear roundedDelta f) regeneratedAmbient := by
    simp [factorValue]
  refine ⟨⟨factorValue_six _ norm_exactDelta_le f,factorValue_six _ norm_roundedDelta_le f,?_⟩,
    ⟨?_,?_,?_⟩⟩
  · rw [hV]
    exact ((factorLinear exactDelta f-factorLinear roundedDelta f).le_of_opNorm_le
      (factorPhase_error f) _).trans
        ((mul_le_mul_of_nonneg_left center_norm_le_thirty delayError_nonneg).trans_eq (by ring))
  · exact ((factorLinear exactDelta f).le_of_opNorm_le (factorExactSlope_norm f) _).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  · exact ((factorLinear roundedDelta f).le_of_opNorm_le (factorRoundSlope_norm f) _).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  · change ‖(factorLinear exactDelta f-factorLinear roundedDelta f) v‖ ≤ _
    rw [one_mul,mul_comm]
    exact (factorLinear exactDelta f-factorLinear roundedDelta f).le_of_opNorm_le (factorPhase_error f) _

theorem phaseProductPair (v : Ambient) (l : List Factor) :
    LinearizedPair (factorsValue exactDelta regeneratedAmbient l)
      (factorsValue roundedDelta regeneratedAmbient l)
      (factorsDerivative exactDelta regeneratedAmbient l v)
      (factorsDerivative roundedDelta regeneratedAmbient l v)
      delayError ‖v‖ ((phaseProductBudget l).height:ℝ)
      ((phaseProductBudget l).slope:ℝ) ((phaseProductBudget l).variation:ℝ) := by
  induction l with
  | nil =>
    simp only [factorsValue,factorsDerivative,phaseProductBudget,Rat.cast_one,Rat.cast_zero,zero_apply]
    exact ⟨⟨by simp,by simp,by simp⟩,⟨by simp,by simp,by simp⟩⟩
  | cons f tail ih =>
    have h := (phaseFactorPair f v).mul ih
    simpa only [phaseProductBudget,VariationBudget.mul,
      Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one,
      factorsValue,factorsDerivative,add_apply,smul_apply,smul_eq_mul] using h

def phaseWordBudget (w : Word) : ℚ :=
  (w.sign.natAbs:ℚ)*(phaseProductBudget w.factors).variation

theorem phaseWord_error (v : Ambient) (w : Word) :
    ‖wordDerivative exactDelta regeneratedAmbient w v-
      wordDerivative roundedDelta regeneratedAmbient w v‖ ≤
      (phaseWordBudget w:ℝ)*delayError*‖v‖ := by
  let O := observationLinear w.observation
  let a := factorsDerivative exactDelta regeneratedAmbient w.factors v
  let b := factorsDerivative roundedDelta regeneratedAmbient w.factors v
  change ‖(w.sign:ℂ) • O a-(w.sign:ℂ) • O b‖ ≤ _
  rw [←smul_sub,←map_sub,norm_smul,Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
  have ho : ‖O (a-b)‖≤‖a-b‖ := by
    simpa only [one_mul] using O.le_of_opNorm_le (norm_observationLinear_le w.observation) (a-b)
  have h := (phaseProductPair v w.factors).derivatives.diff
  change ‖a-b‖≤((phaseProductBudget w.factors).variation:ℝ)*‖v‖*delayError at h
  refine (mul_le_mul_of_nonneg_left (ho.trans h) (by positivity)).trans ?_
  unfold phaseWordBudget
  push_cast
  exact le_of_eq (by ring)

def phaseRowBudget (j : Fin 10) : ℚ :=
  ((residualWords j).map phaseWordBudget).sum

def totalPhaseBudget : ℚ := ∑ j : Fin 10, phaseRowBudget j

theorem totalPhase_small : (30:ℚ)*totalPhaseBudget/(2*(2:ℚ)^80)≤1/10^12 := by native_decide

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
