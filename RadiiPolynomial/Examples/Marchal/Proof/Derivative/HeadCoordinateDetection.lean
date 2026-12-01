import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadPhase
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ProjectedDirections
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ModeLayout
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadDetection
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawRowsReadback

/-! The marked head coordinates separate the allowed finite time rows.
This removes the bounded-step preconditioner from its zero equation. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1250000

private theorem phase_sign_square (j : Fin 10) : reflectionSign j*reflectionSign j=1 := by
  unfold reflectionSign
  split_ifs <;> norm_num

private theorem compress_marked_coeff (x : Ambient) (hx : x∈stateSubmodule)
    (i : Fin activeRows) (n : ℤ) :
    toRealSeq (compress x i) n =
      (realHeadWeight i:ℂ)*phaseInTable (headRow i).1 *
        toRealSeq (x (headRow i).1) ((headRow i).2,n) := by
  rw [compress_projection,extractLane_coeff]
  rcases hr : headRow i with ⟨j,k⟩
  have hφ := phaseInTable_analysis i
  have hn := phaseInTable_reflected i
  rw [hr] at hφ hn
  dsimp only at hφ hn ⊢
  have hw : timeWeight (-k)=timeWeight k := by simp [timeWeight]
  have hW : realHeadWeight i=(if doubleLane j k then 2 else 1)*timeWeight k := by
    simp [realHeadWeight,hr]
  rw [hφ,hw,hW]
  by_cases hd : doubleLane j k=true
  · have hj : j≠9 := by
      have hh := hd
      simp only [doubleLane,Bool.and_eq_true,mirrored,decide_eq_true_eq] at hh
      intro he
      simp [he] at hh
    have ht := ((mem_iff_marks _).mp hx).2.1 j k n hj
    simp only [hd,ite_true,hn,ht,Complex.ofReal_mul,Complex.ofReal_ofNat]
    linear_combination (((timeWeight k:ℝ):ℂ)*phaseInTable j*toRealSeq (x j) (k,n))*
      phase_sign_square j
  · simp [hd]

private theorem compress_zeros_index (x : Ambient) (hx : x∈stateSubmodule)
    (h0 : compress x=0) (i : Fin activeRows) (n : ℤ) :
    toRealSeq (x (headRow i).1) ((headRow i).2,n)=0 := by
  have he := compress_marked_coeff x hx i n
  rw [h0] at he
  change (toRealSeq (0:Parameters)) n = _ at he
  rw [toRealSeq_zero,Pi.zero_apply] at he
  refine (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero ?_ ?_)
  · exact_mod_cast (realHeadWeight_pos i).ne'
  · intro hf
    have hg := norm_phaseInTable (headRow i).1
    simp [hf] at hg

theorem compress_detects_head (x : Ambient) (hx : x∈stateSubmodule)
    (h0 : compress x=0) (j : Fin 10) (p : ℤ×ℤ) (hp : p.1.natAbs ≤ 70) :
    toRealSeq (x j) p=0 := by
  rcases p with ⟨k,n⟩
  have hA := ((mem_iff_marks _).mp hx).2.2 j k n
  have hT := ((mem_iff_marks _).mp hx).2.1 j
  by_cases ha : allowedMode j k
  · by_cases hs : isSine j=true ∧ k=0
    · obtain ⟨hs,rfl⟩ := hs
      have hS : j=4∨j=6∨j=8 := of_decide_eq_true hs
      have hj : j≠9 := by rintro rfl; norm_num at hS
      have hh := hT 0 n hj
      simp [reflectionSign,hS] at hh
      exact (CharZero.eq_neg_self_iff.mp hh)
    · obtain ⟨q,hq⟩ := near_coverage j k (by omega) ⟨ha,hs⟩
      have hk : (nearLayout[q.val]!).2.natAbs ≤ 70 := by
        rw [hq]
        rw [representativeAbs]
        exact hp
      obtain ⟨i,hi⟩ := nearInHead q hk
      have hh := compress_zeros_index x hx h0 i n
      rw [hi,hq] at hh
      change toRealSeq (x j) (representativeMode j k,n)=0 at hh
      unfold representativeMode at hh
      by_cases hP : 3 ≤ j.val ∧ j.val ≤ 8
      · rw [ite_eq_left hP] at hh
        by_cases hneg : k<0
        · rw [show (k.natAbs:ℤ)= -k by omega] at hh
          have hj : j≠9 := by intro h; simp [h] at hP
          rw [hT k n hj] at hh
          refine (mul_eq_zero.mp hh).resolve_left ?_
          intro h
          have hS := phase_sign_square j
          simp [h] at hS
        · rwa [show (k.natAbs:ℤ)=k by omega] at hh
      · rwa [ite_eq_right hP] at hh
  · exact hA ha

theorem step_zero_detects_raw
    (hZ : ‖ContinuousLinearMap.id ℂ ClosedState-closedDerivative regeneratedCenter‖ ≤ 7/10)
    (x : ClosedState) (hx : validatedStep x=0) :
    ∀ j p, rawResidual (fun i => x.val i) j p=0 := by
  apply raw_zero_of_step_and_head x.val
  · exact congrArg Subtype.val hx
  · intro i p hp
    exact compress_detects_head _ (boundedRaw_mem x.property)
      (step_zero_detects_head hZ x hx) i p hp

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
