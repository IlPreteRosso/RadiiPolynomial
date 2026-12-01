import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupCatalogue

/-! The checked multiplier catalogue partitions the product rule on the
actual coefficient space. No norm estimate is used in this identity. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem finite_partition_sum {A K I R : Type*} [DecidableEq K] [Fintype I]
    [AddCommMonoid R] (l : List A) (key : A → K) (idx : I → K) (f : A → R)
    (inj : Function.Injective idx) (h : ∀ a ∈ l, ∃ i, key a=idx i) :
    (∑ i : I, ((l.filter fun a => decide (key a=idx i)).map f).sum) = (l.map f).sum := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl (b : A) (hb : b ∈ l) : ∃ i, key b=idx i := h b (List.mem_cons_of_mem _ hb)
    obtain ⟨i,hi⟩ := h a (by simp)
    have hsplit (j : I) :
        (((a::l).filter fun x => decide (key x=idx j)).map f).sum =
          (if key a=idx j then f a else 0)+((l.filter fun x => decide (key x=idx j)).map f).sum := by
      by_cases he : key a=idx j <;> simp [he]
    simp only [hsplit,Finset.sum_add_distrib,ih hl,List.map_cons,List.sum_cons]
    suffices hsum : (∑ j : I, if key a=idx j then f a else 0)=f a by rw [hsum]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      have he : ¬key a=idx j := fun h' => hj (inj (h'.symm.trans hi))
      simp [he]
    · simp

def multiplierAction (s : Observation) (f : Factor) (v : Ambient) : Family →L[ℂ] Family :=
  let a := factorLinear roundedDelta f v
  match s with
  | .identity => mulLeftCLM a
  | .atZero => mulLeftCLM (atZeroHom a)
  | .average => timeMean.comp (mulLeftCLM a)

theorem termAction_eq (t : SignedTerm) (v : Ambient) :
    termAction roundedDelta regeneratedAmbient v t =
      multiplierAction t.observation t.argument v (termMultiplier t.observation t) := by
  cases t with
  | mk c s f p =>
    cases s <;>
      simp [termAction,multiplierAction,termMultiplier,collapseObservation,
        observationLinear,atZeroHom,map_mul]

theorem groupAction_value (j : Fin 10) (s : Observation) (f : Factor) (v : Ambient) :
    ((selectedTerms j s f).map (termAction roundedDelta regeneratedAmbient v)).sum =
      multiplierAction s f v (groupModel j s f).value := by
  rw [groupModel_value, map_list_sum]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  have ht' := of_decide_eq_true (List.mem_filter.mp ht).2
  exact (termAction_eq t v).trans (by rw [ht'.1,ht'.2]; rfl)

private theorem keepActive (l : List SignedTerm) (v : Ambient) :
    ((l.filter fun t => decide (t.argument≠.frequency)).map
      (termAction roundedDelta regeneratedAmbient v)).sum =
    (l.map (termAction roundedDelta regeneratedAmbient v)).sum := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    by_cases h : t.argument=.frequency
    · have hf : decide (t.argument≠.frequency) = false := decide_eq_false (fun a => a h)
      simp only [List.filter_cons,hf,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih]
      simp [termAction,h,factorLinear]
    · have ht : decide (t.argument≠.frequency) = true := decide_eq_true h
      simp only [List.filter_cons,ht,ite_true,List.map_cons,List.sum_cons,ih]

theorem group_key_exists {j : Fin 10} {t : SignedTerm} (ht : t ∈ rowTerms j)
    (ha : t.argument≠.frequency) : ∃ i, keyOfTerm j t = keyOfTable i := by
  have hm : keyOfTerm j t ∈ formalKeys := by
    unfold formalKeys
    apply List.mem_flatMap.mpr
    refine ⟨j,by simp,?_⟩
    apply List.mem_map.mpr
    exact ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true ha⟩,rfl⟩
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (catalogue_cover _ hm)
  exact ⟨i,hi.symm⟩

def groupedRowValue (v : Ambient) (j : Fin 10) : Family :=
  ∑ i : Fin groupCount,
    let g := catalogue i
    if g.target=j then
      multiplierAction g.observation g.factor v (groupModel j g.observation g.factor).value
    else 0

theorem grouped_derivative_eq (j : Fin 10) (v : Ambient) :
    lowerWordsDerivative roundedDelta regeneratedAmbient j v = groupedRowValue v j := by
  rw [lowerWordsDerivative_expanded,← keepActive (rowTerms j) v]
  let l := (rowTerms j).filter (fun t => decide (t.argument≠.frequency))
  have hc : ∀ t∈l, ∃ i, keyOfTerm j t=keyOfTable i := by
    intro t ht
    exact group_key_exists (List.mem_filter.mp ht).1 (of_decide_eq_true (List.mem_filter.mp ht).2)
  rw [← finite_partition_sum l (keyOfTerm j) keyOfTable
    (termAction roundedDelta regeneratedAmbient v) catalogue_unique hc]
  unfold groupedRowValue
  apply Finset.sum_congr rfl
  intro i _
  let g := catalogue i
  change ((l.filter fun t => decide (keyOfTerm j t = keyOfTable i)).map
      (termAction roundedDelta regeneratedAmbient v)).sum =
    if g.target=j then
      multiplierAction g.observation g.factor v (groupModel j g.observation g.factor).value
    else 0
  by_cases hj : g.target=j
  · rw [ite_eq_left hj]
    have h : l.filter (fun t => decide (keyOfTerm j t=keyOfTable i)) =
        selectedTerms j g.observation g.factor := by
      unfold selectedTerms l
      rw [List.filter_filter]
      apply List.filter_congr
      intro t _
      have hg := catalogue_active i
      have hk : keyOfTerm j t=keyOfTable i ↔ t.observation=g.observation ∧ t.argument=g.factor := by
        rw [←catalogue_key i]
        simp [keyOfTerm,g,hj]
      by_cases ht : t.observation=g.observation ∧ t.argument=g.factor
      · change g.factor≠.frequency at hg
        simp [ht,hg,hk]
      · simp [ht,hk]
    rw [h,groupAction_value]
  · rw [ite_eq_right hj]
    have hz : l.filter (fun t => decide (keyOfTerm j t=keyOfTable i)) = [] := by
      apply List.filter_eq_nil_iff.2
      intro t _
      have ht : ¬keyOfTerm j t=keyOfTable i := by
        rw [←catalogue_key i]
        intro he
        exact hj (congrArg Prod.fst he).symm
      simp [ht]
    rw [hz]
    rfl

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
