import RadiiPolynomial.Examples.Marchal.Proof.Center.ReturnHeadSymmetry

/-! The corrected row swap and the inverse time multiplier preserve
the marked coefficient conditions of the ambient input. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators
open Complex (I)

noncomputable section
set_option maxRecDepth 4096

theorem tailSymbol_neg (k : ℤ) : tailSymbol (-k) = -tailSymbol k := by
  unfold tailSymbol
  rw [Int.natAbs_neg]
  split_ifs
  · simp
  · simp

private theorem tailMarks (j : Fin 10) :
    allowedMode (tailSwap j) = allowedMode j ∧
    (3≤j.val → j≠9 → tailSwap j≠9 ∧ reflectionSign (tailSwap j) = -reflectionSign j) := by
  constructor
  · funext k
    fin_cases j <;>
      simp [tailSwap,allowedMode,Equiv.swap_apply_def,Fin.isValue]
  · fin_cases j <;> norm_num [tailSwap,reflectionSign,Equiv.swap_apply_def,Fin.isValue]

theorem actualTail_at (x : Ambient) (j : Fin 10) :
    actualTail x j = if 3≤j.val then tailDiag (x (tailSwap j)) else 0 := by
  unfold actualTail
  rw [sum_apply]
  let proj := PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j
  change proj (∑ q, tailPart q x) = _
  rw [map_sum,Finset.sum_eq_single j]
  · unfold tailPart proj
    split_ifs
    · simp
    · rfl
  · intro q _ hq
    unfold tailPart proj
    split_ifs
    · simp [Ne.symm hq]
    · rfl
  · simp

theorem actualTail_mem (x : Ambient) (hx : x∈stateSubmodule) :
    actualTail x ∈ stateSubmodule := by
  rcases (mem_iff_marks x).mp hx with ⟨hp,hr,hm⟩
  rw [mem_iff_marks]
  refine ⟨?_,?_,?_⟩
  · intro j k n
    rw [actualTail_at]
    split_ifs with hj
    · simp only [tailDiag,toRealSeq_diagCLM,hp (tailSwap j) k n]
    · rfl
  · intro j k n hj
    rw [actualTail_at]
    split_ifs with hj₀
    · rcases (tailMarks j).2 hj₀ hj with ⟨ht,hs⟩
      simp only [tailDiag,toRealSeq_diagCLM,tailSymbol_neg,hr (tailSwap j) k n ht,hs]
      ring
    · simp only [toRealSeq_zero,Pi.zero_apply,mul_zero]
  · intro j k n hj
    rw [actualTail_at]
    split_ifs with hj₀
    · have h := (tailMarks j).1
      have ht : ¬allowedMode (tailSwap j) k := by rwa [h]
      simp only [tailDiag,toRealSeq_diagCLM,hm (tailSwap j) k n ht,mul_zero]
    · exact congrFun toRealSeq_zero _

theorem sourceReturn_mem (x : Ambient) (hx : x∈stateSubmodule) :
    sourceReturn x ∈ stateSubmodule := by
  have hp := (mem_iff_marks _).mp hx
  have he : sourceReturn x = (roundedHead x+returnCorrection x)+actualTail x := by
    unfold sourceReturn roundedReturn
    simp only [add_apply]
    abel
  rw [he]
  exact Submodule.add_mem _ (source_head_mem x hp.1) (actualTail_mem x hx)

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
