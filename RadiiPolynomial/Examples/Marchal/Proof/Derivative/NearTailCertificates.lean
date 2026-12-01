import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearTailAssembly
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound

/-! Read every near-tail scalar check on the actual rounded derivative.
The window retains the multiplier groups of each tested input lane. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def nearNormalizedCost (j : Fin 10) (k : ℤ) (g : MultiplierTable) : ℚ :=
  if inputRow g.factor=some j then
    ((directionAtoms j k).map fun p => modewiseTail cachedWeights g (readModeBudget g) p.1).sum
  else 0

private theorem direction_time_abs (j : Fin 10) (k : ℤ) (p : ℤ×(ℤ×ℤ))
    (hp : p∈directionAtoms j k) : p.1.natAbs=k.natAbs := by
  unfold directionAtoms at hp
  split_ifs at hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    rfl

private theorem near_cost_cast (j : Fin 10) (k : ℤ) (hk : k.natAbs ≤ 140)
    (g : MultiplierTable) (hg : g.k ≤ 350) :
    (nearNormalizedCost j k g:ℝ)*timeWeight k=analyticalNearTail g j k := by
  unfold nearNormalizedCost analyticalNearTail
  by_cases h : inputRow g.factor=some j
  · rw [ite_eq_left h,ite_eq_left h,Rat.cast_list_sum,List.map_map]
    let l := directionAtoms j k
    have hh (p : ℤ×(ℤ×ℤ)) (hp : p∈l) :
        (modewiseTail cachedWeights g (readModeBudget g) p.1:ℝ)*timeWeight k=
          nearGroupTailCost g p.1 := by
      have ha := direction_time_abs j k p hp
      have hw : timeWeight p.1=timeWeight k := by simp [timeWeight,ha]
      rw [←hw]
      exact modewiseTail_cast g p.1 (by omega) hg
    rw [←List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact hh p hp
  · simp [h]

private theorem sum_fold {A R : Type*} [AddMonoid R] (l : List A) (f : A→R) (x : R) :
    l.foldl (fun z a => z+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [ih,add_assoc]

theorem normalized_near_budget (groups : List MultiplierTable) (q : ℕ) :
    let (j,k) := nearLayout[q]!
    nearTailBudget cachedWeights (modeRecords groups) q =
      (groups.map (nearNormalizedCost j k)).sum/(directionAtoms j k).length := by
  unfold nearTailBudget
  rcases hq : nearLayout[q]! with ⟨j,k⟩
  dsimp only
  congr 1
  unfold modeRecords
  rw [List.foldl_map]
  have h (a : ℚ) (g : MultiplierTable) :
      (if inputRow g.factor=some j then a+
        ((directionAtoms j k).foldl (fun r (m,_) =>
          r+modewiseTail cachedWeights g (readModeBudget g) m) 0)
        else a) = a+nearNormalizedCost j k g := by
    unfold nearNormalizedCost
    by_cases hj : inputRow g.factor=some j
    · rw [ite_eq_left hj,ite_eq_left hj]
      have ht :
          (directionAtoms j k).foldl (fun r (m,_) =>
            r+modewiseTail cachedWeights g (readModeBudget g) m) 0 =
          ((directionAtoms j k).map (fun p =>
            modewiseTail cachedWeights g (readModeBudget g) p.1)).sum := by
        simpa only [zero_add] using
          sum_fold (directionAtoms j k)
            (fun p => modewiseTail cachedWeights g (readModeBudget g) p.1) (0:ℚ)
      rw [ht]
    · simp [hj]
  simp only [h]
  rw [sum_fold,zero_add]

private theorem filter_cost_preserved {A R : Type*} [AddMonoid R]
    (l : List A) (e : A→Bool) (f : A→R) (h : ∀ a∈l, e a=false → f a=0) :
    ((l.filter e).map f).sum=(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hf : e a
    · have ha := h a (by simp) hf
      simp [hf,ha,ht]
    · simp [hf,ht]

private theorem near_window_aggregate (s count c : ℕ) (hc : c<count) (j : Fin 10) (k : ℤ)
    (h : (nearLayout[s+c]!).1=j) :
    ((groupsInWindow s count).map (nearNormalizedCost j k)).sum=
      (groupCatalogue.toList.map (nearNormalizedCost j k)).sum := by
  rw [groupsInWindow_eq]
  apply filter_cost_preserved
  intro g _ hn
  by_cases hc' : inputRow g.factor=some j
  · have hmem : j∈(List.range count).map (fun q => (nearLayout[s+q]!).1) :=
      List.mem_map.mpr ⟨c,List.mem_range.mpr hc,h⟩
    simp [hc',hmem] at hn
  · simp [nearNormalizedCost,hc']

theorem nearTail_checkAt (s count c : ℕ) (hc : c<count)
    (hcheck : nearWindowTailCheck s count=true) (q : Fin nearColumnCount)
    (hq : q.val=s+c) (n : ℤ) :
    ‖actualTail (roundedRawDerivative
      (columnDirection (nearLayout[q.val]!).1 (nearLayout[q.val]!).2 n))‖ ≤
      (89/200:ℝ)*nearWeight q := by
  rcases hslot : nearLayout[q.val]! with ⟨j,k⟩
  have hk := nearLayout_bound q
  rw [hslot] at hk
  have ha : 0<(directionAtoms j k).length := by
    unfold directionAtoms
    split_ifs <;> simp
  have hQ := hcheck
  unfold nearWindowTailCheck nearTailCheck at hQ
  have hQ' := of_decide_eq_true (List.all_eq_true.mp hQ c (List.mem_range.mpr hc))
  have hSlot : nearLayout[s+c]! = (j,k) := by rwa [←hq]
  have hEq := normalized_near_budget (groupsInWindow s count) (s+c)
  rw [hSlot] at hEq
  rw [hEq] at hQ'
  have hF := near_window_aggregate s count c hc j k (congrArg Prod.fst hSlot)
  rw [hF] at hQ'
  have hReal : Rat.cast (K := ℝ)
      ((groupCatalogue.toList.map (nearNormalizedCost j k)).sum/(directionAtoms j k).length) ≤
      Rat.cast (K := ℝ) (89/200:ℚ) := Rat.cast_le.mpr hQ'
  rw [groupCatalogue,Array.toList_ofFn,List.ofFn_eq_map,List.map_map,
    ←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at hReal
  push_cast at hReal
  have hReal' := (div_le_iff₀ (show 0<((directionAtoms j k).length:ℝ) by exact_mod_cast ha)).mp hReal
  refine (nearTail_expr j k n).trans ?_
  have hSum : (∑ i : Fin groupCount, analyticalNearTail (catalogue i) j k) =
      (∑ i : Fin groupCount, (nearNormalizedCost j k (catalogue i):ℝ))*timeWeight k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (near_cost_cast j k hk _ (catalogueTimeBand i)).symm
  have hW : nearWeight q=((directionAtoms j k).length:ℝ)*timeWeight k := by
    unfold nearWeight
    rw [hslot]
  rw [hSum,hW]
  refine (mul_le_mul_of_nonneg_right hReal' (PosWeight.weight_nonneg k)).trans_eq ?_
  ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
