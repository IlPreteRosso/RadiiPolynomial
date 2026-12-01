import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ReturnSplit
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupColumn

/-! Compression retracts the exact marked head coordinates. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem compress_inject (j : Fin 10) (f : Family) :
    compress (injectL j f)=compressPart j f := by
  rw [compress, sum_apply, Finset.sum_eq_single j]
  · change compressPart j (rowProject j (injectL j f)) = _
    rw [project_inject]
    simp
  · intro i _ hi
    change compressPart i (rowProject i (injectL j f)) = 0
    rw [project_inject, ite_eq_right hi, map_zero]
  · simp

theorem compress_insert_mode (i : Fin activeRows) (j : Fin 10) (k : ℤ) (z : Parameters) :
    compress (injectL j (timeInsert k z)) i =
      if headKey i=rowKey j k then
        (((timeWeight k:ℝ):ℂ)*analysisPhase j k) • z
      else 0 := by
  let L : Parameters →L[ℂ] Parameters :=
    (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) i).comp
      ((compressPart j).comp (timeInsert k))
  let S : Parameters →L[ℂ] Parameters :=
    if headKey i=rowKey j k then
      (((timeWeight k:ℝ):ℂ)*analysisPhase j k) • ContinuousLinearMap.id ℂ Parameters
    else 0
  have h : L=S := by
    apply continuousLinearMap_ext
    intro n
    change compressPart j (timeInsert k (paramAtom n)) i = S (paramAtom n)
    have hIns : timeInsert k (paramAtom n) = single (k,n) (1:ℂ) := by
      simp [timeInsert,paramAtom]
    rw [hIns,componentAtom_at]
    by_cases hi : headKey i=rowKey j k <;> simp [S,hi]
  rw [compress_inject]
  have hEval := DFunLike.congr_fun h z
  change compressPart j (timeInsert k z) i = S z at hEval
  by_cases hi : headKey i=rowKey j k <;> simpa [S,hi] using hEval

private theorem headKey_eq_iff (i q : Fin activeRows) :
    headKey i=headKey q ↔ i=q := by
  constructor
  · intro h
    have a := (locate_some_iff i (headRow q).1 (headRow q).2).mpr h
    have b := (locate_some_iff q (headRow q).1 (headRow q).2).mpr rfl
    exact Option.some.inj (a.symm.trans b)
  · rintro rfl
    rfl

private theorem rowKey_neg_of_double (j : Fin 10) (k : ℤ) (h : doubleLane j k=true) :
    rowKey j (-k)=rowKey j k := by
  have hj : mirrored j=true := by
    simp only [doubleLane,Bool.and_eq_true] at h
    exact h.1
  simp [rowKey,hj,Int.natAbs_neg]

private theorem phase_cancel (j : Fin 10) (k : ℤ) :
    analysisPhase j k*insertionPhase j k=1 := by
  unfold insertionPhase analysisPhase
  by_cases hs : sineLane j=true
  · by_cases hk : k<0 <;> simp [hs,hk,Complex.I_mul_I]
  · simp [hs]

private theorem phase_weight (j : Fin 10) (k : ℤ) (w : ℂ) :
    insertionPhase j k*(w*analysisPhase j k)=w := by
  calc
    _ = w*(analysisPhase j k*insertionPhase j k) := by ring
    _ = _ := by rw [phase_cancel,mul_one]

theorem compress_expand_column (i q : Fin activeRows) (z : Parameters) :
    compress (expandCol q z) i = if i=q then z else 0 := by
  rcases hr : headRow q with ⟨j,k⟩
  have hKey : headKey i=rowKey j k ↔ i=q := by
    rw [←show headKey q=rowKey j k by simp [headKey,hr],headKey_eq_iff]
  have hWeight : realHeadWeight q=(if doubleLane j k then 2 else 1)*timeWeight k := by
    simp [realHeadWeight,hr]
  have hWeightC : (((realHeadWeight q:ℝ):ℂ)) ≠ 0 := by
    exact_mod_cast (realHeadWeight_pos q).ne'
  have hW : (((timeWeight k:ℝ):ℂ)) ≠ 0 := by
    exact_mod_cast (PosWeight.weight_pos (w := timeWeight) k).ne'
  have hOpp : timeWeight (-k)=timeWeight k := by simp [timeWeight]
  let c : ℂ := (((realHeadWeight q)⁻¹:ℝ):ℂ)
  have hInsert :
      expandCol q z=c • injectL j (laneInsert j k z) := by
    simp [expandCol,hr,c]
  rw [hInsert,map_smul,PiLp.smul_apply,laneInsert]
  by_cases hb : doubleLane j k=true
  · rw [ite_eq_left hb,add_apply,map_add,map_add,PiLp.add_apply]
    simp only [smul_apply,map_smul,PiLp.smul_apply,compress_insert_mode,
      rowKey_neg_of_double _ _ hb,hKey]
    by_cases h : i=q
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,hOpp]
      simp only [smul_smul]
      rw [phase_weight j k,phase_weight j (-k),←add_smul,smul_smul]
      have hc : c*(((timeWeight k:ℝ):ℂ)+((timeWeight k:ℝ):ℂ))=1 := by
        dsimp [c]
        rw [Complex.ofReal_inv,hWeight,ite_eq_left hb]
        push_cast
        field_simp
        ring
      rw [hc,one_smul]
    · simp [h]
  · rw [ite_eq_right hb]
    simp only [smul_apply,map_smul,PiLp.smul_apply,compress_insert_mode,hKey]
    by_cases h : i=q
    · rw [ite_eq_left h,ite_eq_left h]
      simp only [smul_smul]
      rw [phase_weight j k]
      have hc : c*((timeWeight k:ℝ):ℂ)=1 := by
        dsimp [c]
        rw [hWeight,ite_eq_right hb,one_mul,Complex.ofReal_inv,inv_mul_cancel₀ hW]
      rw [hc,one_smul]
    · simp [h]

theorem compress_expand (z : Head) : compress (expand z)=z := by
  ext i
  unfold expand
  rw [sum_apply,map_sum]
  let P := PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) i
  change P (∑ j, compress (expandCol j (z j)))=z i
  rw [map_sum]
  change (∑ j, compress (expandCol j (z j)) i)=z i
  simp only [compress_expand_column]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
