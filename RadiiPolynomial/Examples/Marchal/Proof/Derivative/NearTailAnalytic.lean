import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FarAnalytic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ColumnAtoms

/-! The individual near-tail modes use the true shifted return divisor.
These bounds preserve the zero delay symbol and the raw observation rows. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem phaseAction_near (f : Factor) (k : ℤ) : ‖phaseAction f k‖ ≤ (phaseUpper f (some k):ℝ) := by
  cases f with
  | delay s j =>
    simp only [phaseAction,phaseUpper,Option.map_some,Option.getD_some,decide_eq_true_eq]
    by_cases hk : s*k%3=0
    · simp only [hk,ite_true,Rat.cast_zero,roundedSymbol,norm_zero,le_rfl]
    · rw [ite_eq_right hk,Rat.cast_ofNat]
      exact roundedSymbol_le s k
  | state j => simp [phaseAction,phaseUpper]
  | reflected j => simp [phaseAction,phaseUpper]
  | frequency => simp [phaseAction,phaseUpper]

theorem tail_timeMean_zero (f : Family) : tailDiag (timeMean f)=0 := by
  apply ext_toRealSeq
  funext p
  simp only [tailDiag,timeMean,toRealSeq_diagCLM,toRealSeq_zero,Pi.zero_apply]
  by_cases h : p.1=0
  · simp [h,tailSymbol]
  · simp [h]

theorem nearShiftGain_rewrite (k m : ℤ) :
    nearShiftGain k m =
      if 70<(m+k).natAbs then timeWeight (m+k)/(m+k).natAbs else 0 := by
  unfold nearShiftGain
  rw [tailSymbol_exactNorm]
  split_ifs <;> simp [div_eq_mul_inv]

def nearGroupTailCost (g : MultiplierTable) (k : ℤ) : ℝ :=
  if g.observation=.identity then
    (phaseUpper g.factor (some k):ℝ) *
      modeCost g (nearShiftGain (modeAction g.factor k))
  else 0

theorem near_mode_return (g : MultiplierTable) (hg : geometryCheck g) (hn : modeBudgetCheck g=true)
    (hz : g.observation=.atZero → g.k=0)
    {j : Fin 10} (hj : inputRow g.factor=some j) (k n : ℤ) (c : ℂ) (hc : ‖c‖=1) :
    ‖actualTail (injectL g.target (multiplierAction g.observation g.factor
      (injectL j (single (k,n) c)) (groupValue g)))‖ ≤ nearGroupTailCost g k := by
  let a : ℂ := phaseAction g.factor k*c
  let m := modeAction g.factor k
  have ha : ‖a‖ ≤ (phaseUpper g.factor (some k):ℝ) := by
    dsimp [a]
    rw [norm_mul,hc,mul_one]
    exact phaseAction_near _ _
  have hcol : factorLinear roundedDelta g.factor (injectL j (single (k,n) c))=single (m,n) a :=
    factor_atom hj k n c
  refine (norm_actualTail_inject_le _ _).trans ?_
  rcases ho : g.observation with _ | _ | _
  · simp only [multiplierAction,ho,hcol,mulLeftCLM_apply,nearGroupTailCost,ite_true]
    rw [mul_comm (single (m,n) a)]
    refine (near_group_tail g hg hn (m,n) a).trans ?_
    unfold modeCost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    change ((↑(readModeBudget g)[r]! / ↑g.den):ℝ) *
        (‖a‖*nearShiftGain m ((r:ℤ)-g.k)) ≤ _
    have hnrm : 0≤nearShiftGain m ((r:ℤ)-g.k) :=
      mul_nonneg (PosWeight.weight_nonneg _) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hnrm)
      (show (0:ℝ)≤(↑(readModeBudget g)[r]! / ↑g.den) by positivity)).trans_eq ?_
    dsimp [m]
    ring
  · simp only [multiplierAction,ho,hcol,nearGroupTailCost,atZero_single,mulLeftCLM_apply]
    rw [ite_eq_right (by decide : Observation.atZero≠.identity)]
    rw [mul_comm (single (0,n) a)]
    rw [groupEmb_of_zero_time g hg (hz ho)]
    have hOne : (single (0,n) a:Family)=
        embSnd timeWeight parameterWeight (single n a) := by
      rw [single_smul (0,n),single_smul n,map_smul,embSnd_single]
    rw [hOne,←map_mul,tail_embedded_zero,norm_zero]
  · simp only [multiplierAction,ho,hcol,nearGroupTailCost,
      ContinuousLinearMap.comp_apply,mulLeftCLM_apply,tail_timeMean_zero,norm_zero]
    rw [ite_eq_right (by decide : Observation.average≠.identity)]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
