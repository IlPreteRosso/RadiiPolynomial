import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupNorms
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailAtoms

/-! Convert a verified multiplier's mode magnitudes into observation
bounds for the actual coefficient operators. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem modewise_norm_bound {F : Type*} [NormedAddCommGroup F]
    (g : MultiplierTable) (geometry : geometryCheck g) (numbers : modeBudgetCheck g=true)
    (L : Family →+ F) (cost : ℤ → ℝ) (nonneg : ∀ k, 0≤cost k)
    (atomBound : ∀ p : ℤ×ℤ, ∀ c : ℂ, ‖L (single p c)‖≤‖c‖*cost p.1) :
    ‖L (groupValue g)‖≤∑ k ∈ Finset.range (2*g.k+1),
      (((readModeBudget g)[k]! : ℝ)/(g.den:ℝ))*cost ((k:ℤ)-g.k) := by
  rw [groupValue_synthesis g geometry]
  unfold rectangle
  simp_rw [map_sum]
  calc
    _ ≤ ∑ n ∈ Finset.range (2*g.n+1), ∑ k ∈ Finset.range (2*g.k+1),
        ‖L (single (signedIndex g.k g.n k n) (coeffValue g (signedIndex g.k g.n k n)))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n ∈ Finset.range (2*g.n+1), ∑ k ∈ Finset.range (2*g.k+1),
        ‖coeffValue g (signedIndex g.k g.n k n)‖*cost ((k:ℤ)-g.k) := by
      apply Finset.sum_le_sum
      intro n _
      exact (Finset.sum_le_sum fun k _ => atomBound _ _)
    _ = ∑ k ∈ Finset.range (2*g.k+1),
        (∑ n ∈ Finset.range (2*g.n+1), ‖coeffValue g (signedIndex g.k g.n k n)‖)*
          cost ((k:ℤ)-g.k) := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (rowMagnitude_le g numbers (Finset.mem_range.mp hk)) (nonneg _)

def observedMultiplier (U V : Family →L[ℂ] Family) : Family →+ (Family →L[ℂ] Family) where
  toFun m := U.comp ((mulLeftCLM m).comp V)
  map_zero' := by ext f; simp
  map_add' := by
    intro a b
    ext f
    simp [add_mul]

def weightedTailGain (m : ℤ) : ℝ := timeWeight m/(farDivisor m:ℝ)

theorem far_group_tail (g : MultiplierTable) (geometry : geometryCheck g)
    (numbers : modeBudgetCheck g=true) :
    ‖tailDiag.comp ((mulLeftCLM (groupValue g)).comp farProject)‖ ≤
      ∑ k ∈ Finset.range (2*g.k+1),
        (((readModeBudget g)[k]! : ℝ)/(g.den:ℝ))*weightedTailGain ((k:ℤ)-g.k) := by
  apply modewise_norm_bound g geometry numbers (observedMultiplier tailDiag farProject)
  · intro k
    exact div_nonneg (PosWeight.weight_nonneg k) (by positivity)
  · intro p c
    change ‖farReturnAtom p c‖ ≤ ‖c‖*weightedTailGain p.1
    exact (norm_farReturnAtom_le p c).trans_eq (by unfold weightedTailGain; ring)

theorem norm_farProject_le : ‖farProject‖≤1 := by unfold farProject; exact norm_diagCLM_le _ _ _ zero_le_one
theorem norm_headProject_le : ‖headProject‖≤1 := by unfold headProject; exact norm_diagCLM_le _ _ _ zero_le_one

theorem norm_mulLeft_le (f : Family) : ‖mulLeftCLM f‖≤‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact norm_mul_le _ _

def headFarGain (m : ℤ) : ℝ := if 70<m.natAbs then timeWeight m else 0

theorem far_group_head (g : MultiplierTable) (geometry : geometryCheck g)
    (numbers : modeBudgetCheck g=true) :
    ‖headProject.comp ((mulLeftCLM (groupValue g)).comp farProject)‖ ≤
      ∑ k ∈ Finset.range (2*g.k+1),
        (((readModeBudget g)[k]! : ℝ)/(g.den:ℝ))*headFarGain ((k:ℤ)-g.k) := by
  apply modewise_norm_bound g geometry numbers (observedMultiplier headProject farProject)
  · intro k
    unfold headFarGain
    split_ifs <;> first | exact le_rfl | exact PosWeight.weight_nonneg _
  · intro p c
    change ‖headProject.comp ((mulLeftCLM (single p c : Family)).comp farProject)‖ ≤ _
    by_cases h : 70<p.1.natAbs
    · rw [headFarGain,ite_eq_left h]
      calc
        _ ≤ ‖headProject‖*‖(mulLeftCLM (single p c : Family)).comp farProject‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖(single p c : Family)‖*1) :=
          mul_le_mul norm_headProject_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (norm_mulLeft_le _) norm_farProject_le (norm_nonneg _) (norm_nonneg _)))
              (norm_nonneg _) zero_le_one
        _ = _ := by
          rw [one_mul,mul_one,norm_single,WeightedScalar.fiberTrivialization_weight]
          change ‖c‖*(timeWeight p.1*1)=_
          rw [mul_one]
    · rw [far_head_atom_zero p c (by omega),headFarGain,ite_eq_right h,norm_zero,mul_zero]

def nearShiftGain (q m : ℤ) : ℝ := timeWeight (m+q)*‖tailSymbol (m+q)‖

def tailByAtom (q : ℤ×ℤ) (a : ℂ) : Family →+ Family where
  toFun f := tailDiag (f*single q a)
  map_zero' := by simp
  map_add' := by intros; simp [add_mul]

theorem near_group_tail (g : MultiplierTable) (geometry : geometryCheck g)
    (numbers : modeBudgetCheck g=true) (q : ℤ×ℤ) (a : ℂ) :
    ‖tailDiag (groupValue g*single q a)‖ ≤
      ∑ k ∈ Finset.range (2*g.k+1),
        (((readModeBudget g)[k]! : ℝ)/(g.den:ℝ))*(‖a‖*nearShiftGain q.1 ((k:ℤ)-g.k)) := by
  apply modewise_norm_bound g geometry numbers (tailByAtom q a) (fun m => ‖a‖*nearShiftGain q.1 m)
  · intro k
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (PosWeight.weight_nonneg _) (norm_nonneg _))
  · intro p c
    change ‖tailDiag ((single p c : Family)*single q a)‖ ≤ _
    rw [single_smul q a,mul_smul_comm,map_smul,norm_smul,tail_atom_exact,nearShiftGain]
    exact le_of_eq (by ring)

theorem groupValue_norm (g : MultiplierTable) (geometry : geometryCheck g)
    (numbers : modeBudgetCheck g=true) :
    ‖groupValue g‖≤∑ k ∈ Finset.range (2*g.k+1),
      (((readModeBudget g)[k]! : ℝ)/(g.den:ℝ))*timeWeight ((k:ℤ)-g.k) := by
  apply modewise_norm_bound g geometry numbers (AddMonoidHom.id Family)
  · exact PosWeight.weight_nonneg
  · intro p c
    change ‖(single p c : Family)‖≤_
    rw [norm_single,WeightedScalar.fiberTrivialization_weight]
    change ‖c‖*(timeWeight p.1*1)≤_
    rw [mul_one]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
