import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearTailCasting
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueAction
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepReadback

/-! Sum the observed group returns on an entire signed near direction.
The principal derivative belongs entirely to the archived head. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def groupOperator (g : MultiplierTable) : Ambient →L[ℂ] Ambient :=
  let M := mulLeftCLM (groupValue g)
  let B := factorLinear roundedDelta g.factor
  (injectL g.target).comp <|
    match g.observation with
    | .identity => M.comp B
    | .atZero => M.comp (atZeroHom.toContinuousLinearMap.comp B)
    | .average => timeMean.comp (M.comp B)

theorem groupOperator_apply (g : MultiplierTable) (x : Ambient) :
    groupOperator g x=injectL g.target (multiplierAction g.observation g.factor x (groupValue g)) := by
  unfold groupOperator
  rcases ho : g.observation with _ | _ | _ <;>
    simp [multiplierAction,mul_comm (groupValue g)]

def analyticalNearTail (g : MultiplierTable) (j : Fin 10) (k : ℤ) : ℝ :=
  if inputRow g.factor=some j then
    ((directionAtoms j k).map fun p => nearGroupTailCost g p.1).sum
  else 0

private theorem list_triangle {X : Type*} [NormedAddCommGroup X] {ι : Type*}
    (l : List ι) (f : ι→X) (cost : ι→ℝ) (h : ∀ a∈l, ‖f a‖ ≤ cost a) :
    ‖(l.map f).sum‖ ≤ (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a (by simp))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

private theorem direction_scalar_unit (j : Fin 10) (k : ℤ) (p : ℤ×(ℤ×ℤ))
    (hp : p∈directionAtoms j k) : ‖gaussianValue p.2‖=1 := by
  unfold directionAtoms at hp
  split_ifs at hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> simp [gaussianValue,gauss]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> simp [gaussianValue,gauss]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    simp [gaussianValue,gauss]

theorem norm_groupDirection_tail (g : MultiplierTable) (hg : geometryCheck g)
    (hn : modeBudgetCheck g=true) (hz : g.observation=.atZero → g.k=0)
    (j : Fin 10) (k n : ℤ) :
    ‖actualTail (if inputRow g.factor=some j then groupOperator g (columnDirection j k n) else 0)‖ ≤
      analyticalNearTail g j k := by
  unfold analyticalNearTail
  by_cases h : inputRow g.factor=some j
  · rw [ite_eq_left h,ite_eq_left h]
    let L : Family →L[ℂ] Ambient := actualTail.comp ((groupOperator g).comp (injectL j))
    let f : ℤ×(ℤ×ℤ)→Family := fun p => single (p.1,n) (gaussianValue p.2)
    change ‖L ((List.map f (directionAtoms j k)).sum)‖ ≤ _
    rw [map_list_sum,List.map_map]
    apply list_triangle
    intro p hp
    change ‖actualTail (groupOperator g (injectL j (f p)))‖ ≤ nearGroupTailCost g p.1
    rw [groupOperator_apply]
    exact near_mode_return g hg hn hz h p.1 n (gaussianValue p.2) (direction_scalar_unit j k p hp)
  · simp [h]

theorem actualTail_truncation_zero (v : Ambient) :
    actualTail (gatherRows truncationCLM v)=0 := by
  ext j
  rw [actualTail_at]
  by_cases h : 3 ≤ j.val
  · rw [ite_eq_left h,gatherRows_apply,truncationCLM_apply,tailDiag_truncate_rows]
    rfl
  · simp [h]

theorem roundedRaw_split (v : Ambient) :
    roundedRawDerivative v =
      gatherRows truncationCLM v+
        gatherRows (fun i => lowerWordsDerivative roundedDelta regeneratedAmbient i) v := by
  ext i
  simp only [roundedRawDerivative,gatherRows_apply,add_apply,PiLp.add_apply]

theorem nearTail_expr (j : Fin 10) (k n : ℤ) :
    ‖actualTail (roundedRawDerivative (columnDirection j k n))‖ ≤
      ∑ i : Fin groupCount, analyticalNearTail (catalogue i) j k := by
  rw [roundedRaw_split,map_add,actualTail_truncation_zero,zero_add,columnDirection,
    grouped_derivative_ambient,map_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  unfold catalogueAction tableAction
  simp only [←groupOperator_apply]
  exact norm_groupDirection_tail _ (catalogue_geometry i) (catalogue_modes i)
    (catalogue_atZero i) j k n

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
