import RadiiPolynomial.Examples.Marchal.Proof.Derivative.BranchFromDefect
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadReadOperator
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The finite head return detects zero over the parameter algebra.
Existence of a right inverse follows from the actual closed-state
derivative defect and the split head coordinates. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

private theorem derivative_intertwines {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {u : X →L[ℂ] Y} {f : X→X} {g : Y→Y} {x : X}
    {df : X→L[ℂ] X} {dg : Y→L[ℂ] Y}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg (u x))
    (hc : (fun y => u (f y))=(fun y => g (u y))) (v : X) :
    u (df v)=dg (u v) := by
  have hl := (u.hasFDerivAt (x := f x)).comp x hf
  have hr := hg.comp x (u.hasFDerivAt (x := x))
  change HasFDerivAt (fun y => u (f y)) (u.comp df) x at hl
  rw [hc] at hl
  exact DFunLike.congr_fun (hl.unique hr) v

theorem closedDerivative_readback (x v : ClosedState) :
    (closedDerivative x v).val=stepDerivative x.val v.val := by
  have hIncl (w : ClosedState) : stateInclusion w = w.val := rfl
  have hEq : (fun w : ClosedState => stateInclusion (validatedStep w)) =
      (fun w : ClosedState => stepAmbient (stateInclusion w)) := by
    funext w
    rw [hIncl,hIncl]
    rfl
  have hg : HasFDerivAt stepAmbient (stepDerivative x.val) (stateInclusion x) := by
    rw [hIncl]
    exact step_hasFDerivAt x.val
  have he := derivative_intertwines (u := stateInclusion) (closed_hasFDerivAt x) hg hEq v
  simpa only [hIncl] using he

theorem surjective_closedDerivative
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10) :
    Function.Surjective (closedDerivative regeneratedCenter) := by
  have hR : ‖ContinuousLinearMap.id ℝ ClosedState-closedRealDerivative regeneratedCenter‖<1 := by
    rw [realDefect_eq]
    exact hZ.trans_lt (by norm_num)
  obtain ⟨V,hV,_⟩ := invertible_comp_form (B := closedRealDerivative regeneratedCenter) hR
  intro y
  have hy := congrArg (fun f : ClosedState →L[ℝ] ClosedState => f y) hV
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hy
  exact ⟨V y,hy⟩

theorem archivedHead_basisLift
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10)
    (i : Fin activeRows) :
    ∃ z, archivedHeadLinear z=Pi.single i 1 := by
  let b : Head := WithLp.toLp 1 (Pi.single i (1:Parameters))
  have hb : ∀ j : Fin activeRows, parameterEven (b j) := by
    intro j n
    have hrow : b j = if j=i then (1:Parameters) else 0 := by
      simp [b,Pi.single_apply]
    rw [hrow]
    split_ifs
    · simp only [one_eq_single_zero,toRealSeq_single,neg_eq_zero]
    · rfl
  let s : ClosedState := ⟨expand b,expand_mem b hb⟩
  obtain ⟨v,hv⟩ := surjective_closedDerivative hZ s
  have hVal : stepDerivative regeneratedAmbient v.val=expand b := by
    have hc : regeneratedCenter.val=regeneratedAmbient := rfl
    have hs : s.val=expand b := rfl
    have he := closedDerivative_readback regeneratedCenter v
    rw [hv,hs,hc] at he
    exact he.symm
  have hHead := congrArg (fun x : Ambient => compress x) hVal
  rw [compress_stepDerivative,compress_expand] at hHead
  exact ⟨(compress (rawDerivative regeneratedAmbient v.val)).ofLp,congrArg WithLp.ofLp hHead⟩

theorem archivedHead_injective
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10) :
    Function.Injective archivedHeadLinear := by
  classical
  apply OrzechProperty.injective_of_surjective_endomorphism
  choose z hz using archivedHead_basisLift hZ
  intro x
  refine ⟨∑ i : Fin activeRows, x i • z i,?_⟩
  rw [map_sum]
  funext j
  simp only [map_smul,hz,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem step_zero_detects_head
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10)
    (x : ClosedState) (hx : validatedStep x=0) : compress (boundedRaw x.val)=0 := by
  have hStep : stepAmbient x.val=0 := congrArg Subtype.val hx
  have h := congrArg (fun x : Ambient => compress x) hStep
  rw [compress_step,map_zero] at h
  have hA := congrArg WithLp.ofLp h
  change archivedHeadLinear (compress (boundedRaw x.val)).ofLp=0 at hA
  apply (WithLp.equiv 1 (Fin activeRows → Parameters)).injective
  apply archivedHead_injective hZ
  change archivedHeadLinear (compress (boundedRaw x.val)).ofLp=archivedHeadLinear 0
  rwa [map_zero]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
