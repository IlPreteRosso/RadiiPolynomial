import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearTailAnalytic
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NearLayoutSound

/-! The rational near-mode check uses a cached time weight. This
lemma identifies its exact value with the analytic mode cost. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem list_fold_sum {A R : Type*} [AddMonoid R] (l : List A) (f : A→R) (x : R) :
    l.foldl (fun z i => z+f i) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih => simp [ih,add_assoc]

theorem cachedWeight_cast (k : ℤ) (h : k.natAbs<491) :
    (cachedWeights[k.natAbs]! : ℝ)=timeWeight k := by
  unfold cachedWeights
  rw [getElem!_pos _ _ (by simpa only [Array.size_ofFn] using h),Array.getElem_ofFn]
  exact rationalTimeWeight_cast k

theorem modewiseTail_cast (g : MultiplierTable) (k : ℤ)
    (hk : k.natAbs ≤ 140) (hg : g.k ≤ 350) :
    (modewiseTail cachedWeights g (readModeBudget g) k:ℝ)*timeWeight k=nearGroupTailCost g k := by
  let m : ℤ := modeAction g.factor k
  have hm : m.natAbs=k.natAbs := modeAction_abs g.factor k
  have hd : (timeWeight k:ℝ)≠0 := (PosWeight.weight_pos _).ne'
  have htime : (cachedWeights[m.natAbs]! : ℝ)=timeWeight k := by
    rw [cachedWeight_cast m (by omega)]
    simp [timeWeight,hm]
  unfold nearGroupTailCost
  change ((if g.observation=.identity then
      phaseUpper g.factor (some k) *
        (List.range (2*g.k+1)).foldl (fun z (r : ℕ) =>
          if 70<(m+((r:ℤ)-g.k)).natAbs then
            z+(readModeBudget g)[r]!*cachedWeights[(m+((r:ℤ)-g.k)).natAbs]!/
              ((m+((r:ℤ)-g.k)).natAbs:ℚ)
          else z) (0:ℚ) /
        ((g.den:ℚ)*cachedWeights[m.natAbs]!)
      else 0:ℚ):ℝ)*timeWeight k=_
  by_cases obs : g.observation=.identity
  · rw [ite_eq_left obs,ite_eq_left obs,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,htime]
    have hfold :
        ((List.range (2*g.k+1)).foldl
          (fun total (idx : ℕ) =>
            if 70<(m+((idx:ℤ)-g.k)).natAbs then
              total+(readModeBudget g)[idx]!*cachedWeights[(m+((idx:ℤ)-g.k)).natAbs]!/
                ((m+((idx:ℤ)-g.k)).natAbs:ℚ)
            else total) (0:ℚ)) =
        ∑ r ∈ Finset.range (2*g.k+1),
          (if 70<(m+((r:ℤ)-g.k)).natAbs then
            (readModeBudget g)[r]!*cachedWeights[(m+((r:ℤ)-g.k)).natAbs]!/
              ((m+((r:ℤ)-g.k)).natAbs:ℚ)
           else 0) := by
      let gain (r : ℕ) : ℚ :=
        if 70<(m+((r:ℤ)-g.k)).natAbs then
          (readModeBudget g)[r]!*cachedWeights[(m+((r:ℤ)-g.k)).natAbs]!/
            ((m+((r:ℤ)-g.k)).natAbs:ℚ)
        else 0
      have hf :
          (fun (total : ℚ) (idx : ℕ) =>
            if 70<(m+((idx:ℤ)-g.k)).natAbs then
              total+(readModeBudget g)[idx]!*cachedWeights[(m+((idx:ℤ)-g.k)).natAbs]!/
                ((m+((idx:ℤ)-g.k)).natAbs:ℚ)
            else total) = fun (total : ℚ) (idx : ℕ) => total+gain idx := by
        funext total idx
        dsimp only [gain]
        split_ifs <;> simp
      rw [hf,list_fold_sum,zero_add,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    rw [hfold,Rat.cast_sum]
    have hpart (r : ℕ) (hr : r<2*g.k+1) :
        ((if 70<(m+((r:ℤ)-g.k)).natAbs then
          (readModeBudget g)[r]!*cachedWeights[(m+((r:ℤ)-g.k)).natAbs]!/
            ((m+((r:ℤ)-g.k)).natAbs:ℚ)
          else 0:ℚ):ℝ) =
          ((readModeBudget g)[r]!:ℝ)*nearShiftGain m ((r:ℤ)-g.k) := by
      have hsmall : (m+((r:ℤ)-g.k)).natAbs<491 := by
        have hl : (((r:ℤ)-g.k).natAbs)≤350 := by omega
        have hh := Int.natAbs_add_le m ((r:ℤ)-g.k)
        omega
      rw [nearShiftGain_rewrite,add_comm ((r:ℤ)-g.k) m]
      split_ifs with he
      · rw [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,
          cachedWeight_cast _ hsmall,mul_div_assoc]
      · simp
    rw [Finset.sum_congr rfl (fun r hr => hpart r (Finset.mem_range.mp hr)),modeCost]
    have hsum :
        (∑ r ∈ Finset.range (2*g.k+1),
          ((readModeBudget g)[r]!:ℝ)/(g.den:ℝ)*nearShiftGain m ((r:ℤ)-g.k)) =
        (∑ r ∈ Finset.range (2*g.k+1),
          ((readModeBudget g)[r]!:ℝ)*nearShiftGain m ((r:ℤ)-g.k))/(g.den:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hsum]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp [hd]
  · simp [obs]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
