import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadLinear

/-! Coordinate equations for the normalized time projection and insertion. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped ENNReal BigOperators

noncomputable section
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10
  norm_num⟩

def selectColumn (k : ℤ) (p : ℤ×ℤ) : Parameters :=
  if p.1=k then paramAtom p.2 else 0

theorem selectColumn_bound (k : ℤ) (p : ℤ × ℤ) :
    ‖selectColumn k p‖ ≤
      1*FiberTrivialization.weight (E := WeightedScalar ℂ (prodWeight timeWeight parameterWeight)) p := by
  rw [one_mul,WeightedScalar.fiberTrivialization_weight]
  change ‖selectColumn k p‖ ≤ timeWeight p.1 * 1
  have h : 1 ≤ timeWeight p.1 := one_le_pow₀ Fact.out
  unfold selectColumn
  split
  · simpa only [norm_paramAtom,mul_one] using h
  · simp only [norm_zero,mul_one]
    exact (by norm_num : (0:ℝ) ≤ 1).trans h

def selectTime (k : ℤ) : Family →L[ℂ] Parameters :=
  liftCLM (selectColumn k) 1 (selectColumn_bound k)

@[simp] theorem selectTime_single (k : ℤ) (p : ℤ×ℤ) :
    selectTime k (single p (1:ℂ)) = selectColumn k p := by
  simp [selectTime]

theorem selectTime_coeff (k : ℤ) (f : Family) (n : ℤ) :
    toRealSeq (selectTime k f) n = toRealSeq f (k,n) := by
  let L : Family →L[ℂ] ℂ := (coeffCLM n).comp (selectTime k)
  have h : L = coeffCLM (k,n) := by
    apply continuousLinearMap_ext
    rintro ⟨l,m⟩
    change toRealSeq (selectTime k (single (l,m) (1:ℂ))) n =
      toRealSeq (single (l,m) (1:ℂ) : Family) (k,n)
    rw [selectTime_single,toRealSeq_single]
    by_cases h : l=k
    · subst l
      simp [selectColumn,paramAtom,toRealSeq_single]
    · simp [selectColumn,h,Ne.symm h,toRealSeq_zero]
  exact DFunLike.congr_fun h f

theorem timeInsert_coeff (k : ℤ) (f : Parameters) (p : ℤ×ℤ) :
    toRealSeq (timeInsert k f) p = if p.1=k then toRealSeq f p.2 else 0 := by
  let L : Parameters →L[ℂ] ℂ := (coeffCLM p).comp (timeInsert k)
  by_cases hk : p.1=k
  · have h : L = coeffCLM p.2 := by
      apply continuousLinearMap_ext
      intro n
      change toRealSeq (timeInsert k (single n (1:ℂ))) p = toRealSeq (single n (1:ℂ) : Parameters) p.2
      rcases p with ⟨l,m⟩
      change l=k at hk
      subst l
      simp [timeInsert,toRealSeq_single]
    rw [ite_eq_left hk]
    exact DFunLike.congr_fun h f
  · have h : L = 0 := by
      apply continuousLinearMap_ext
      intro n
      change toRealSeq (timeInsert k (single n (1:ℂ))) p = 0
      have hp : p ≠ (k,n) := fun e => hk (congrArg Prod.fst e)
      simp [timeInsert,toRealSeq_single,hp]
    rw [ite_eq_right hk]
    exact DFunLike.congr_fun h f

private theorem headKey_injective :
    ∀ i j : Fin activeRows, headKey i=headKey j → i=j := by native_decide

theorem locate_some_iff (i : Fin activeRows) (j : Fin 10) (k : ℤ) :
    locate j k = some i ↔ headKey i = rowKey j k := by
  unfold locate
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun i => headKey i == rowKey j k) h)
  · intro h
    cases e : (List.finRange activeRows).find? (fun i => headKey i == rowKey j k) with
    | none =>
      exfalso
      exact (List.find?_eq_none.mp e i (by simp)) (beq_iff_eq.mpr h)
    | some q =>
      have hq : headKey q = rowKey j k := beq_iff_eq.mp (List.find?_some (p := fun i => headKey i == rowKey j k) e)
      exact congrArg some (headKey_injective _ _ (hq.trans h.symm))

theorem componentAtom_at (i : Fin activeRows) (j : Fin 10) (p : ℤ×ℤ) :
    compressPart j (single p (1:ℂ)) i =
      if headKey i = rowKey j p.1 then
        (((timeWeight p.1:ℝ):ℂ)*analysisPhase j p.1) • paramAtom p.2
      else 0 := by
  rw [compressPart,liftCLM_single,one_smul]
  unfold sourceColumn
  cases h : locate j p.1 with
  | none =>
    have hn : headKey i ≠ rowKey j p.1 := by
      intro e
      have hk := (locate_some_iff i j p.1).mpr e
      rw [h] at hk
      contradiction
    simp [hn]
  | some q =>
    by_cases he : q=i
    · subst q
      simp [(locate_some_iff i j p.1).mp h]
    · have hn : headKey i ≠ rowKey j p.1 := by
        intro e
        have hk := (locate_some_iff i j p.1).mpr e
        rw [h] at hk
        exact he (Option.some.inj hk)
      simp [hn,he]

/-- The ordinary two-mode extraction, with the synthesis amplitude absorbed
in the head coordinate. -/
def extractLane (j : Fin 10) (k : ℤ) : Family →L[ℂ] Parameters :=
  let a : ℂ := ((timeWeight k:ℝ):ℂ)*analysisPhase j k
  let b : ℂ := ((timeWeight (-k):ℝ):ℂ)*analysisPhase j (-k)
  let f : Family →L[ℂ] Parameters := a • selectTime k
  if doubleLane j k then f+b • selectTime (-k) else f

private theorem rowKey_same (j : Fin 10) (k l : ℤ) :
    rowKey j k = rowKey j l ↔ l=k ∨ (doubleLane j k = true ∧ l=-k) := by
  by_cases hm : mirrored j = true
  · simp only [rowKey,hm,ite_true,Prod.mk.injEq,true_and,Int.natCast_inj,
      Int.natAbs_eq_natAbs_iff, doubleLane, Bool.true_and, decide_eq_true_eq]
    omega
  · simp [rowKey,hm,doubleLane,eq_comm]

set_option maxHeartbeats 800000 in
theorem compressPart_projection (i : Fin activeRows) (j : Fin 10) :
    (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) i).comp (compressPart j) =
      if j=(headRow i).1 then extractLane j (headRow i).2 else 0 := by
  apply continuousLinearMap_ext
  intro p
  rw [ContinuousLinearMap.comp_apply]
  change compressPart j (single p (1:ℂ)) i = _
  rw [componentAtom_at]
  rcases hrow : headRow i with ⟨j₀,k⟩
  by_cases hj : j=j₀
  · subst j
    have hkey : headKey i = rowKey j₀ p.1 ↔ p.1=k ∨ (doubleLane j₀ k=true ∧ p.1=-k) := by
      simp only [headKey,hrow]
      exact rowKey_same _ _ _
    simp only [extractLane]
    by_cases hp : p.1=k
    · rcases p with ⟨l,n⟩
      change l=k at hp
      subst l
      have he : headKey i = rowKey j₀ k := hkey.mpr (Or.inl rfl)
      rw [ite_eq_left he]
      by_cases hk : doubleLane j₀ k=true
      · have hn : k ≠ -k := by
          have hh : mirrored j₀=true ∧ k ≠ 0 := by
            simpa only [doubleLane,Bool.and_eq_true,decide_eq_true_eq] using hk
          exact fun he => hh.2 (by omega)
        simp [hk,selectColumn,hn]
      · simp [hk,selectColumn]
    · by_cases hm : doubleLane j₀ k=true
      · by_cases hn : p.1=-k
        · have he := hkey.mpr (Or.inr ⟨hm,hn⟩)
          have hne : -k ≠ k := fun e => hp (hn.trans e)
          simp [he,hm,selectColumn,hn,hne]
        · have he : headKey i ≠ rowKey j₀ p.1 := fun e => by
            rcases hkey.mp e with h | h
            · exact hp h
            · exact hn h.2
          simp [he,hm,selectColumn,hp,hn]
      · have he : headKey i ≠ rowKey j₀ p.1 := fun e => by
          rcases hkey.mp e with h | h
          · exact hp h
          · exact hm h.1
        simp [he,hm,selectColumn,hp]
  · have hn : headKey i ≠ rowKey j p.1 := fun e => by
      apply hj
      have h := congrArg Prod.fst e
      simpa only [headKey,hrow,rowKey] using h.symm
    simp [hn,hj]

theorem compress_projection (x : Ambient) (i : Fin activeRows) :
    compress x i = extractLane (headRow i).1 (headRow i).2 (x (headRow i).1) := by
  unfold compress
  rw [sum_apply]
  let P : Head →L[ℂ] Parameters := PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) i
  change P (∑ j : Fin 10, compressPart j (x j)) = _
  rw [map_sum]
  rw [Finset.sum_eq_single (headRow i).1]
  · have h := DFunLike.congr_fun (compressPart_projection i (headRow i).1)
      (x (headRow i).1)
    simpa [P] using h
  · intro j _ hne
    have h := DFunLike.congr_fun (compressPart_projection i j) (x j)
    simpa [P,hne] using h
  · simp

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
