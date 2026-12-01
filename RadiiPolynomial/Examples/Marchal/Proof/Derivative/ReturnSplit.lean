import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailAtoms
import RadiiPolynomial.Examples.Marchal.Proof.Center.SourceReturnSpec

/-! The archived return only sees the time head in its matrix part.
The corrected tail sees exactly the diagonal return on the high modes. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem layoutInHead : ∀ i : Fin activeRows, (headRow i).2.natAbs≤70 := by native_decide

theorem headProject_coeff (f : Family) (p : ℤ×ℤ) (h : p.1.natAbs≤70) :
    toRealSeq (headProject f) p=toRealSeq f p := by
  rw [headProject,toRealSeq_diagCLM,ite_eq_left h,one_mul]

theorem extractLane_head (j : Fin 10) (k : ℤ) (hk : k.natAbs≤70) (f : Family) :
    extractLane j k (headProject f)=extractLane j k f := by
  apply ext_toRealSeq
  funext n
  rw [extractLane_coeff,extractLane_coeff,headProject_coeff _ _ hk]
  have hkn : (-k).natAbs≤70 := by simpa using hk
  rw [headProject_coeff _ _ hkn]

theorem compress_inject_head (i : Fin 10) (f : Family) :
    compress (injectL i (headProject f))=compress (injectL i f) := by
  ext j
  rw [compress_projection,compress_projection]
  have hk := layoutInHead j
  rcases hr : headRow j with ⟨l,k⟩
  rw [hr] at hk
  change extractLane l k ((injectL i (headProject f)) l)=extractLane l k ((injectL i f) l)
  by_cases h : l=i
  · subst l
    have hleft : (injectL i (headProject f)) i=headProject f := by simp
    have hright : (injectL i f) i=f := by simp
    rw [hleft,hright]
    exact extractLane_head i k hk f
  · simp [injectL_apply,h]

theorem tailDiag_head_zero (f : Family) : tailDiag (headProject f)=0 := by
  apply ext_toRealSeq
  funext p
  simp only [headProject,tailDiag,toRealSeq_diagCLM,toRealSeq_zero,Pi.zero_apply]
  by_cases h : p.1.natAbs≤70
  · have hn : ¬70<p.1.natAbs := not_lt_of_ge h
    simp [tailSymbol,hn,h]
  · simp [h]

theorem actualTail_inject_head_zero (i : Fin 10) (f : Family) :
    actualTail (injectL i (headProject f))=0 := by
  ext j
  rw [actualTail_at]
  by_cases hj : 3≤j.val
  · rw [ite_eq_left hj]
    by_cases h : tailSwap j=i
    · simp [injectL_apply,PiLp.single_apply,h,tailDiag_head_zero]
    · simp [injectL_apply,h]
  · simp [hj]

theorem sourceReturn_split_row (i : Fin 10) (f : Family) :
    sourceReturn (injectL i f)=
      sourceReturn (injectL i (headProject f))+actualTail (injectL i f) := by
  rw [sourceReturn_readback,sourceReturn_readback,compress_inject_head,
    actualTail_inject_head_zero,add_zero]

theorem norm_actualTail_inject_le (i : Fin 10) (f : Family) :
    ‖actualTail (injectL i f)‖ ≤ ‖tailDiag f‖ := by
  rw [sumNorm]
  calc
    _ ≤ ∑ j : Fin 10, ‖tailDiag ((injectL i f) (tailSwap j))‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [actualTail_at]
      split_ifs <;> simp
    _ = ∑ j : Fin 10, ‖tailDiag ((injectL i f) j)‖ :=
      Equiv.sum_comp tailSwap (fun j : Fin 10 => ‖tailDiag ((injectL i f) j)‖)
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [injectL_apply,hj]
      · simp

theorem norm_return_row_le (i : Fin 10) (f : Family) :
    ‖sourceReturn (injectL i f)‖ ≤ 30*‖headProject f‖+‖tailDiag f‖ := by
  rw [sourceReturn_split_row]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_actualTail_inject_le i f))
  simpa only [injectL_norm] using
    sourceReturn.le_of_opNorm_le norm_sourceReturn_le (injectL i (headProject f))

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
