import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative

/-! A common derivative bound on the marked ball, used in grid transfer
and the physical parameter-derivative estimate. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 750000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

local instance : NormalizedWeight (prodWeight timeWeight parameterWeight) where
  weight_zero := by simp [prodWeight,timeWeight,parameterWeight,unitWeight]

def wordSlope (w : Word) : ℚ :=
  (w.sign.natAbs:ℚ)*(productBudget w.factors).slope

def rowSlope (j : Fin 10) : ℚ := ((residualWords j).map wordSlope).sum

def totalSlope : ℚ := ∑ j : Fin 10, rowSlope j

theorem totalSlope_check : 700+totalSlope≤14000 := by native_decide

theorem wordSlope_apply (x h : Ambient) (hx : ‖x-regeneratedAmbient‖≤1/10^6) (w : Word) :
    ‖wordDerivative exactDelta x w h‖≤(wordSlope w:ℝ)*‖h‖ := by
  let M := observationLinear w.observation
  let d := factorsDerivative exactDelta x w.factors h
  have hObs : ‖M d‖≤‖d‖ := by
    simpa only [one_mul] using M.le_of_opNorm_le (norm_observationLinear_le w.observation) d
  have hD := (productPair x x h hx hx w.factors).derivatives.left
  change ‖d‖≤((productBudget w.factors).slope:ℝ)*‖h‖ at hD
  change ‖(w.sign:ℂ) • M d‖≤_
  rw [norm_smul,Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
  refine (mul_le_mul_of_nonneg_left (hObs.trans hD) (by positivity)).trans ?_
  simp [wordSlope,mul_assoc]

theorem norm_lowerDerivative_apply (x h : Ambient) (hx : ‖x-regeneratedAmbient‖≤1/10^6)
    (j : Fin 10) : ‖lowerWordsDerivative exactDelta x j h‖≤(rowSlope j:ℝ)*‖h‖ := by
  unfold lowerWordsDerivative rowSlope
  induction residualWords j with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons,add_apply,Rat.cast_add]
    exact ((norm_add_le _ _).trans (add_le_add (wordSlope_apply x h hx w) ih)).trans_eq (by ring)

theorem norm_truncationCLM (j : Fin 10) : ‖truncationCLM j‖≤70 := by
  have h (j : Fin 10) : ‖finiteDeriv.comp (rowProject j)‖≤70 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul norm_finiteDeriv_le (norm_rowProject_le j) (norm_nonneg _) (by norm_num)).trans_eq
        (mul_one _))
  fin_cases j <;> simp [truncationCLM,h]

theorem norm_rawDerivative_le (x : Ambient) (hx : ‖x-regeneratedAmbient‖≤1/10^6) :
    ‖rawDerivative x‖≤14000 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro h
  rw [sumNorm]
  simp only [rawDerivative,gatherRows_apply,add_apply]
  have hs (i : Fin 10) :
      ‖truncationCLM i h + lowerWordsDerivative exactDelta x i h‖ ≤
        (70+(rowSlope i:ℝ))*‖h‖ :=
    ((norm_add_le _ _).trans (add_le_add
      ((truncationCLM i).le_of_opNorm_le (norm_truncationCLM i) h)
      (norm_lowerDerivative_apply x h hx i))).trans_eq (by ring)
  refine (Finset.sum_le_sum fun i _ => hs i).trans ?_
  rw [←Finset.sum_mul,Finset.sum_add_distrib,←Rat.cast_sum]
  have hbudget : Rat.cast (K := ℝ) ((700:ℚ)+totalSlope)≤Rat.cast (K := ℝ) (14000:ℚ) :=
    Rat.cast_le.mpr totalSlope_check
  push_cast at hbudget
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [totalSlope,nsmul_eq_mul,show (10:ℝ)*70=700 by norm_num] using hbudget

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
