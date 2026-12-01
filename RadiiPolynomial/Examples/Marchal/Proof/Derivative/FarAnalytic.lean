import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReturnSplit
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FarObservations
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCatalogue
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupColumn
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueAction
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RoundedStepDerivative

/-! Analytic far-mode bounds for the actual round-phase derivative
returned through the archived operator. The principal derivative is
cancelled exactly before taking norms. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def farPhaseBound (f : Factor) : ℚ :=
  match f with | .delay _ _ => 2 | _ => 1

theorem phaseAction_far (f : Factor) (k : ℤ) : ‖phaseAction f k‖≤(farPhaseBound f:ℝ) := by
  cases f with
  | delay s j => simpa only [phaseAction,farPhaseBound,Rat.cast_ofNat] using roundedSymbol_le s k
  | frequency => simp [phaseAction,farPhaseBound]
  | state j => simp [phaseAction,farPhaseBound]
  | reflected j => simp [phaseAction,farPhaseBound]

theorem modeAction_abs (f : Factor) (k : ℤ) : (modeAction f k).natAbs=k.natAbs := by
  cases f <;> simp [modeAction]

theorem single_far_norm (f : Factor) (k n : ℤ) :
    ‖(single (modeAction f k,n) (phaseAction f k):Family)‖ ≤
      (farPhaseBound f:ℝ)*timeWeight k := by
  rw [norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖phaseAction f k‖*((11/10:ℝ)^(modeAction f k).natAbs*1)≤_
  rw [modeAction_abs,mul_one]
  exact mul_le_mul_of_nonneg_right (phaseAction_far f k) (by positivity)

def farGroupCost (g : MultiplierTable) : ℝ :=
  (farPhaseBound g.factor:ℝ) *
    match g.observation with
    | .identity => 30*modeCost g headFarGain+modeCost g weightedTailGain
    | .atZero => 30*modeCost g timeWeight/(timeWeight 141)
    | .average => 0

private theorem modeCost_nonneg (g : MultiplierTable) (s : ℤ→ℝ) (hs : ∀ k, 0≤s k) :
    0≤modeCost g s := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (by positivity) (hs _)

private theorem headFarGain_nonneg (m : ℤ) : 0≤headFarGain m := by
  unfold headFarGain
  split_ifs
  · exact PosWeight.weight_nonneg _
  · exact le_rfl

private theorem weightedTailGain_nonneg (m : ℤ) : 0≤weightedTailGain m := by
  unfold weightedTailGain
  exact div_nonneg (PosWeight.weight_nonneg _) (Nat.cast_nonneg _)

def farCostSelected (j : Fin 10) (g : MultiplierTable) : ℝ :=
  if inputRow g.factor=some j then farGroupCost g else 0

theorem far_mode_return (g : MultiplierTable) (hg : geometryCheck g)
    (hn : modeBudgetCheck g=true)
    (hz : g.observation=.atZero → g.k=0) (ha : g.observation=.average → g.k=0)
    (j : Fin 10) (k n : ℤ) (hk : 140<k.natAbs) :
    ‖sourceReturn (tableAction j (single (k,n) 1) g)‖ ≤
      farCostSelected j g*timeWeight k := by
  by_cases hj : inputRow g.factor=some j
  swap
  · simp [tableAction,farCostSelected,hj]
  rw [farCostSelected,ite_eq_left hj]
  let f : Family := single (modeAction g.factor k,n) (phaseAction g.factor k)
  have hcol : factorLinear roundedDelta g.factor (injectL j (single (k,n) 1))=f := by
    simpa only [mul_one] using factor_atom hj k n (1:ℂ)
  have hf : farProject f=f := by
    unfold f
    rw [farProject_single,modeAction_abs,ite_eq_left hk]
  have hnrm := single_far_norm g.factor k n
  change ‖f‖≤_ at hnrm
  rcases ho : g.observation with _ | _ | _
  · have ha' : tableAction j (single (k,n) 1) g=injectL g.target (groupValue g*f) := by
      unfold tableAction
      rw [ite_eq_left hj]
      simp only [multiplierAction,ho,hcol,mulLeftCLM_apply,mul_comm f]
    rw [ha',farGroupCost,ho]
    have hh := far_identityHead g hg hn f
    have ht := far_identityTail g hg hn f
    rw [hf] at hh ht
    have hRet := norm_return_row_le g.target (groupValue g*f)
    refine hRet.trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) ht).trans ?_
    calc
      _ = (30*modeCost g headFarGain+modeCost g weightedTailGain)*‖f‖ := by ring
      _ ≤ (30*modeCost g headFarGain+modeCost g weightedTailGain)*
          ((farPhaseBound g.factor:ℝ)*timeWeight k) := by
        exact mul_le_mul_of_nonneg_left hnrm
          (add_nonneg (mul_nonneg (by norm_num) (modeCost_nonneg _ _ headFarGain_nonneg))
            (modeCost_nonneg _ _ weightedTailGain_nonneg))
      _ = _ := by ring
  · have ha' : tableAction j (single (k,n) 1) g=injectL g.target
        (groupValue g*atZeroHom f) := by
      unfold tableAction
      rw [ite_eq_left hj]
      simp only [multiplierAction,ho,hcol,mulLeftCLM_apply,mul_comm (atZeroHom f)]
    rw [ha',farGroupCost,ho]
    have hh := far_zeroHead g hg hn f
    have ht := far_zeroTail g hg (hz ho) f
    rw [hf] at hh ht
    have hRet := norm_return_row_le g.target (groupValue g*atZeroHom f)
    refine hRet.trans ?_
    rw [ht,norm_zero,add_zero]
    refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_
    calc
      _ = (30*modeCost g timeWeight/(timeWeight 141))*‖f‖ := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hnrm (by
        apply div_nonneg
        exact mul_nonneg (by norm_num) (modeCost_nonneg _ _ PosWeight.weight_nonneg)
        exact PosWeight.weight_nonneg _)).trans_eq (by ring)
  · have ha' : tableAction j (single (k,n) 1) g=injectL g.target
        (timeMean (groupValue g*f)) := by
      unfold tableAction
      rw [ite_eq_left hj]
      simp only [multiplierAction,ho,hcol,ContinuousLinearMap.comp_apply,mulLeftCLM_apply,mul_comm f]
    rw [ha',farGroupCost,ho,mul_zero,zero_mul]
    have hzero := far_average_zero g hg hn (ha ho) f
    rw [hf] at hzero
    rw [hzero,map_zero,map_zero,norm_zero]

def rationalTimeWeight (k : ℤ) : ℚ := (11/10:ℚ)^k.natAbs

theorem rationalTimeWeight_cast (k : ℤ) : (rationalTimeWeight k:ℝ)=timeWeight k := by
  unfold rationalTimeWeight timeWeight
  push_cast
  rfl

def modeCostQ (g : MultiplierTable) (cost : ℤ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range (2*g.k+1),
    (((readModeBudget g)[k]! : ℚ)/(g.den:ℚ))*cost ((k:ℤ)-g.k)

theorem modeCostQ_cast (g : MultiplierTable) (q : ℤ→ℚ) (r : ℤ→ℝ)
    (h : ∀ k, (q k:ℝ)=r k) : (modeCostQ g q:ℝ)=modeCost g r := by
  unfold modeCostQ modeCost
  push_cast
  simp only [h]

def farGroupCostQ (g : MultiplierTable) : ℚ :=
  farPhaseBound g.factor *
    match g.observation with
    | .identity => 30*modeCostQ g (fun k => if 70<k.natAbs then rationalTimeWeight k else 0) +
        modeCostQ g (fun k => rationalTimeWeight k/(farDivisor k:ℚ))
    | .atZero => 30*modeCostQ g rationalTimeWeight/(rationalTimeWeight 141)
    | .average => 0

theorem farGroupCostQ_cast (g : MultiplierTable) : (farGroupCostQ g:ℝ)=farGroupCost g := by
  unfold farGroupCostQ farGroupCost
  rcases ho : g.observation with _ | _ | _
  · rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
    have hh : (modeCostQ g (fun k => if 70<k.natAbs then rationalTimeWeight k else 0):ℝ)=
        modeCost g headFarGain := by
      apply modeCostQ_cast
      intro k
      unfold headFarGain
      split_ifs <;> simp [rationalTimeWeight_cast]
    have ht : (modeCostQ g (fun k => rationalTimeWeight k/(farDivisor k:ℚ)):ℝ)=
        modeCost g weightedTailGain := by
      apply modeCostQ_cast
      intro k
      simp [weightedTailGain,rationalTimeWeight_cast]
    rw [hh,ht]
  · rw [Rat.cast_mul,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
      modeCostQ_cast _ _ _ rationalTimeWeight_cast,rationalTimeWeight_cast]
  · simp


end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
