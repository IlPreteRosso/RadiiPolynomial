import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative

/-! The finite raw head and the returned tail refer to the same
literal recurrence. Anchor rows have time support only at mode zero. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem boundedRaw_head_readback (x : Ambient) (i : Fin 10) (p : ℤ×ℤ)
    (h : p.1.natAbs ≤ 70) :
    toRealSeq (boundedRaw x i) p=rawResidual (fun j => x j) i p := by
  unfold rawResidual
  change toRealSeq (truncateDerivative x i+lowerWords exactDelta x i) p =
    derivativeRows (fun j => x j) i p+toRealSeq (lowerOrder (fun j => x j) i) p
  rw [exactLowerWords,toRealSeq_add,Pi.add_apply]
  congr 1
  fin_cases i <;>
    simp [truncateDerivative,derivativeRows,timeDeriv,finiteDeriv,derivSymbol,h,toRealSeq_diagCLM,
      toRealSeq_zero,Fin.isValue]

theorem boundedRaw_anchor_readback (x : Ambient) (i : Fin 10) (p : ℤ×ℤ) (h : i.val<3) :
    toRealSeq (boundedRaw x i) p=rawResidual (fun j => x j) i p := by
  unfold rawResidual
  change toRealSeq (truncateDerivative x i+lowerWords exactDelta x i) p =
    derivativeRows (fun j => x j) i p+toRealSeq (lowerOrder (fun j => x j) i) p
  rw [exactLowerWords]
  fin_cases i <;> norm_num [Fin.isValue] at h
  all_goals simp [truncateDerivative,derivativeRows]

theorem step_zero_detects_all_tail (x : Ambient) (h : stepAmbient x=0)
    (i : Fin 10) (p : ℤ×ℤ) (hp : 70<p.1.natAbs) :
    rawResidual (fun j => x j) i p=0 := by
  by_cases hi : 3 ≤ i.val
  · exact step_zero_detects_tail x h i hi p hp
  · rw [←boundedRaw_anchor_readback x i p (by omega)]
    apply anchors_timeSupport x i (by omega) p
    intro he
    simp [he] at hp

theorem raw_zero_of_step_and_head (x : Ambient) (h : stepAmbient x=0)
    (hHead : ∀ (i : Fin 10) (p : ℤ×ℤ), p.1.natAbs ≤ 70 → toRealSeq (boundedRaw x i) p=0) :
    ∀ (i : Fin 10) (p : ℤ×ℤ), rawResidual (fun j => x j) i p=0 := by
  intro i p
  by_cases hp : p.1.natAbs ≤ 70
  · rw [←boundedRaw_head_readback x i p hp]
    exact hHead i p hp
  · exact step_zero_detects_all_tail x h i p (by omega)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
