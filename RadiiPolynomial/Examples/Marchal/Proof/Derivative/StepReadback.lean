import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepCarrier
import RadiiPolynomial.Examples.Marchal.Proof.Center.SourceReturnSpec

/-! The bounded step agrees with the literal graph equation in every
returned tail row. This gives the tail half of zero detection. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped Matrix BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

private theorem layoutInHead : ∀ i : Fin activeRows, (headRow i).2.natAbs≤70 := by native_decide

theorem expansion_outside_head (h : Head) (i : Fin 10) (p : ℤ×ℤ) (hp : 70<p.1.natAbs) :
    toRealSeq (expand h i) p=0 := by
  unfold expand
  rw [sum_apply]
  let L := (coeffCLM p).comp (rowProject i)
  change L (∑ j, (expandCol j).comp
    (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin activeRows => Parameters) j) h)=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rcases hrow : headRow j with ⟨r,k⟩
  have hk := layoutInHead j
  rw [hrow] at hk
  have hn₁ : p.1≠k := fun e => hp.not_ge (e.symm ▸ hk)
  have hn₂ : p.1≠ -k := by
    intro e
    exact hp.not_ge (by simpa [e] using hk)
  change toRealSeq (expandCol j (h j) i) p=0
  have hAt : expandCol j (h j) i =
      if i=r then (((realHeadWeight j)⁻¹:ℝ):ℂ) • laneInsert r k (h j) else 0 := by
    unfold expandCol
    simp [hrow,PiLp.single_apply]
  rw [hAt]
  by_cases he : i=r
  · rw [ite_eq_left he,toRealSeq_smul,Pi.smul_apply]
    unfold laneInsert
    split_ifs
    · simp [add_apply,smul_apply,toRealSeq_add,toRealSeq_smul,timeInsert_coeff,hn₁,hn₂]
    · simp [smul_apply,toRealSeq_smul,timeInsert_coeff,hn₁]
  · simp [he,toRealSeq_zero]

theorem tailDiag_truncation (f : Family) : tailDiag (finiteDeriv f)=0 := by
  apply ext_toRealSeq
  funext p
  simp only [tailDiag,finiteDeriv,toRealSeq_diagCLM,toRealSeq_zero,Pi.zero_apply]
  by_cases h : 70<p.1.natAbs
  · have hn : ¬p.1.natAbs≤70 := not_le_of_gt h
    simp [derivSymbol,hn]
  · simp [tailSymbol,h]

theorem tailDiag_truncate_rows (x : Ambient) (j : Fin 10) :
    tailDiag (truncateDerivative x j)=0 := by
  fin_cases j <;>
    simp [truncateDerivative,tailDiag_truncation]

theorem step_tail_readback (x : Ambient) (j : Fin 10) (p : ℤ×ℤ)
    (hp : 70<p.1.natAbs) :
    toRealSeq (stepAmbient x j) p =
      tailReturn (rawResidual (fun i => x i)) j p := by
  rw [← tailFamily_coeff]
  unfold stepAmbient
  rw [sourceReturn_readback]
  change toRealSeq (highInput x j +
    (expand (WithLp.toLp 1 (archivedMatrix.mulVec (compress (boundedRaw x)).ofLp)) j+
      actualTail (boundedRaw x) j)) p = _
  simp only [toRealSeq_add,Pi.add_apply,expansion_outside_head _ _ _ hp,zero_add]
  have h :
      actualTail (boundedRaw x) j =
        if 3≤j.val then tailDiag (lowerOrder (fun i => x i) (tailSwap j)) else 0 := by
    rw [actualTail_at]
    by_cases hj : 3≤j.val
    · rw [ite_eq_left hj,ite_eq_left hj]
      change tailDiag (truncateDerivative x (tailSwap j)+lowerWords exactDelta x (tailSwap j)) = _
      rw [exactLowerWords,map_add,tailDiag_truncate_rows,zero_add]
    · simp [hj]
  rw [h]
  change toRealSeq (if j.val<3 then 0 else highProject (x j)) p +
    toRealSeq (if 3≤j.val then tailDiag (lowerOrder (fun i => x i) (tailSwap j)) else 0) p =
    toRealSeq (tailFamily (fun i => x i) j) p
  fin_cases j <;>
    simp [Fin.isValue,tailFamily,tailReorder,tailSwap,Equiv.swap_apply_def,toRealSeq_zero,
      toRealSeq_add]

theorem step_zero_detects_tail (x : Ambient) (hx : stepAmbient x=0)
    (j : Fin 10) (hj : 3≤j.val) (p : ℤ×ℤ) (hp : 70<p.1.natAbs) :
    rawResidual (fun i => x i) j p=0 := by
  have hTail :
      tailReturn (rawResidual (fun i=>x i)) (tailSwap j) p =0 := by
    rw [← step_tail_readback x (tailSwap j) p hp,hx]
    exact congrFun toRealSeq_zero p
  have hSym : tailSymbol p.1≠0 := by
    rw [tailSymbol,ite_eq_left hp]
    apply inv_ne_zero
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast (show p.1≠0 by intro h; simp [h] at hp)
  have ht := (mul_eq_zero.mp hTail).resolve_left hSym
  fin_cases j <;> norm_num [Fin.isValue] at hj
  all_goals simpa [tailSwap,Equiv.swap_apply_def,tailReorder,Fin.isValue,Matrix.cons_val_zero'] using ht

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
