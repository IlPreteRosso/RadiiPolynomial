import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FarAssembly
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CatalogueNumbers

/-! Read the cached rational far check back at the analytic aggregate.
The cached and uncached weights have the same exact rational value. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

private theorem cache_exact (k : ℤ) (hk : k.natAbs<491) :
    cachedWeights[k.natAbs]! = rationalTimeWeight k := by
  unfold cachedWeights
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using hk),Array.getElem_ofFn]
  rfl

private theorem phaseFar_exact (f : Factor) : phaseUpper f none=farPhaseBound f := by
  cases f <;> rfl

private theorem fold_cost {A R : Type*} [AddMonoid R] (l : List A) (f : A→R) (x : R) :
    l.foldl (fun z a => z+f a) x = x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [ih,add_assoc]

def farCell (g : MultiplierTable) (r : ℕ) : ℚ×ℚ :=
  let m := ((r:ℤ)-g.k).natAbs
  let b := phaseUpper g.factor none*(readModeBudget g)[r]!*cachedWeights[m]!/(g.den:ℚ)
  (if 70<m then b else 0, b/(max 71 (141-m):ℕ))

theorem normalizedFar_identity (g : MultiplierTable) (h : g.observation=.identity) :
    normalizedFar cachedWeights g (readModeBudget g) =
      ((List.range (2*g.k+1)).map (farCell g)).sum := by
  unfold normalizedFar
  rw [h]
  change (List.range (2*g.k+1)).foldl (fun z r => z+farCell g r) 0 = _
  rw [fold_cost,zero_add]

private theorem sum_fst (l : List (ℚ×ℚ)) :
    l.sum.1=(l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using congrArg (fun q : ℚ => a.1+q) ih

private theorem sum_snd (l : List (ℚ×ℚ)) :
    l.sum.2=(l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using congrArg (fun q : ℚ => a.2+q) ih

theorem normalizedFar_cost (g : MultiplierTable) (hk : g.k ≤ 350)
    (hZero : g.observation=.atZero → g.k=0) :
    let B := normalizedFar cachedWeights g (readModeBudget g)
    30*B.1+B.2=farGroupCostQ g := by
  rcases h : g.observation with _ | _ | _
  · rw [normalizedFar_identity g h]
    dsimp only
    rw [sum_fst,sum_snd,List.map_map,List.map_map,
      ←List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      ←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    unfold farGroupCostQ modeCostQ
    rw [h]
    have hCell (r : ℕ) (hr : r<2*g.k+1) :
        (farCell g r).1=
          farPhaseBound g.factor * (((readModeBudget g)[r]!:ℚ)/(g.den:ℚ))*
            (if 70<((r:ℤ)-g.k).natAbs then rationalTimeWeight ((r:ℤ)-g.k) else 0)
        ∧ (farCell g r).2 =
          farPhaseBound g.factor * (((readModeBudget g)[r]!:ℚ)/(g.den:ℚ))*
            (rationalTimeWeight ((r:ℤ)-g.k)/(farDivisor ((r:ℤ)-g.k):ℚ)) := by
      let m : ℤ := (r:ℤ)-g.k
      have hm : m.natAbs<491 := by dsimp [m]; omega
      have hC := cache_exact m hm
      simp only [farCell,phaseFar_exact]
      change (if 70<m.natAbs then _ else 0)=_ ∧ _=_
      rw [hC]
      constructor
      · split_ifs <;> ring
      · unfold farDivisor
        ring
    have hA :
        (∑ r ∈ Finset.range (2*g.k+1), (farCell g r).1) =
          farPhaseBound g.factor*
            ∑ r ∈ Finset.range (2*g.k+1),
              ((readModeBudget g)[r]!:ℚ)/(g.den:ℚ)*
                (if 70<((r:ℤ)-g.k).natAbs then rationalTimeWeight ((r:ℤ)-g.k) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r hr => by
        rw [(hCell r (Finset.mem_range.mp hr)).1,mul_assoc])
    have hB :
        (∑ r ∈ Finset.range (2*g.k+1), (farCell g r).2) =
          farPhaseBound g.factor*
            ∑ r ∈ Finset.range (2*g.k+1),
              ((readModeBudget g)[r]!:ℚ)/(g.den:ℚ)*
                (rationalTimeWeight ((r:ℤ)-g.k)/(farDivisor ((r:ℤ)-g.k):ℚ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r hr => by
        rw [(hCell r (Finset.mem_range.mp hr)).2,mul_assoc])
    change 30*(∑ r ∈ Finset.range (2*g.k+1), (farCell g r).1) +
      (∑ r ∈ Finset.range (2*g.k+1), (farCell g r).2) = _
    rw [hA,hB]
    ring
  · unfold normalizedFar farGroupCostQ modeCostQ
    rw [h,hZero h]
    have hh := cache_exact (141:ℤ) (by decide)
    change cachedWeights[141]! = rationalTimeWeight 141 at hh
    rw [hh,phaseFar_exact]
    simp only [Nat.mul_zero,zero_add,Finset.sum_range_one,Nat.cast_zero,sub_zero]
    have he : rationalTimeWeight 0=1 := by norm_num [rationalTimeWeight]
    rw [he,mul_one]
    ring
  · simp [normalizedFar,farGroupCostQ,h]

private theorem mixed_fold (xs : List ModeRecord) (j : Fin 10) (b : ℚ×ℚ) :
    let T := xs.foldl (fun (h,t) (g,data) =>
      if inputRow g.factor=some j then
        let (a,b) := normalizedFar cachedWeights g data
        (h+a,t+b)
      else (h,t)) b
    30*T.1+T.2 = 30*b.1+b.2 + (xs.map (fun (g,data) =>
      if inputRow g.factor=some j then
        30*(normalizedFar cachedWeights g data).1+(normalizedFar cachedWeights g data).2
      else 0)).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨g,data⟩
    rcases b with ⟨u,v⟩
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    split_ifs <;> ring

theorem catalogueFarCost_eq (j : Fin 10) :
    catalogueFarCost j=farBudget cachedWeights (modeRecords groupCatalogue.toList) j := by
  unfold farBudget
  dsimp only
  have h := mixed_fold (modeRecords groupCatalogue.toList) j (0,0)
  dsimp only at h
  rw [h]
  simp only [mul_zero,zero_add,modeRecords,List.map_map,groupCatalogue,Array.toList_ofFn,
    List.ofFn_eq_map,
    ←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Function.comp_apply]
  unfold catalogueFarCost
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : inputRow (catalogue i).factor=some j
  · simp only [h,ite_true]
    exact (normalizedFar_cost _ (catalogueTimeBand i) (catalogue_atZero i)).symm
  · simp only [h,ite_false]

theorem catalogueFarCost_check (j : Fin 10) (hj : 3 ≤ j.val) :
    catalogueFarCost j ≤ 13/40 := by
  rw [catalogueFarCost_eq]
  have h := wholeFarTail
  unfold farTailCheck at h
  have hw := List.all_eq_true.mp h (j.val-3) (List.mem_range.mpr (by
    have hlt := j.isLt
    omega))
  have hi : (⟨(j.val-3+3)%10,Nat.mod_lt _ (by decide)⟩:Fin 10)=j := by
    apply Fin.ext
    have hl := j.isLt
    dsimp
    omega
  rw [hi] at hw
  exact of_decide_eq_true hw

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
