import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadSplit
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepReadback
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The finite head readback of the actual archived step and derivative. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

theorem compress_zero_of_head_zero (x : Ambient)
    (h : ∀ (j : Fin 10) (p : ℤ×ℤ), p.1.natAbs ≤ 70 → toRealSeq (x j) p=0) :
    compress x=0 := by
  ext i
  change compress x i=0
  rw [compress_projection]
  apply ext_toRealSeq
  funext n
  rw [extractLane_coeff,toRealSeq_zero,Pi.zero_apply]
  have hk := layoutInHead i
  rw [h _ _ hk]
  have hn : (-(headRow i).2).natAbs ≤ 70 := by simpa using hk
  rw [h _ _ hn]
  split_ifs <;> simp

theorem compress_high (x : Ambient) : compress (highInput x)=0 := by
  apply compress_zero_of_head_zero
  intro j p hp
  change toRealSeq (if j.val<3 then (0:Family) else highProject (x j)) p=0
  by_cases hj : j.val<3
  · simp [hj,toRealSeq_zero]
  · have hq : ¬70<p.1.natAbs := not_lt_of_ge hp
    simp [hj,highProject,toRealSeq_diagCLM,hq]

theorem compress_actualTail (x : Ambient) : compress (actualTail x)=0 := by
  apply compress_zero_of_head_zero
  intro j p hp
  rw [actualTail_at]
  by_cases hj : 3 ≤ j.val
  · have hq : ¬70<p.1.natAbs := not_lt_of_ge hp
    simp [hj,tailDiag,tailSymbol,toRealSeq_diagCLM,hq]
  · simp [hj,toRealSeq_zero]

def archivedHeadLinear : (Fin activeRows → Parameters) →ₗ[Parameters] (Fin activeRows → Parameters) :=
  archivedMatrix.mulVecLin

def archivedHeadApply (z : Head) : Head :=
  WithLp.toLp 1 (archivedHeadLinear z.ofLp)

theorem compress_sourceReturn (x : Ambient) :
    compress (sourceReturn x)=archivedHeadApply (compress x) := by
  rw [sourceReturn_readback,map_add,compress_expand,compress_actualTail,add_zero]
  rfl

theorem compress_step (x : Ambient) :
    compress (stepAmbient x)=archivedHeadApply (compress (boundedRaw x)) := by
  rw [stepAmbient,map_add,compress_high,zero_add,compress_sourceReturn]

theorem compress_stepDerivative (x v : Ambient) :
    compress (stepDerivative x v)=archivedHeadApply (compress (rawDerivative x v)) := by
  rw [stepDerivative,add_apply,ContinuousLinearMap.comp_apply,map_add,highCLM_apply,compress_high,
    zero_add,compress_sourceReturn]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
