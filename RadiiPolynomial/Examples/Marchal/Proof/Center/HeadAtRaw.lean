import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadCoordinates
import RadiiPolynomial.Examples.Marchal.Proof.Center.RawRealization

/-! The normalized projection of the actual decoded raw rows. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped ENNReal BigOperators
open Complex (I)

noncomputable section
set_option maxRecDepth 4096

def paramSynth (N : ℕ) (f : ℤ → ℂ) : Parameters :=
  ∑ i ∈ Finset.range (2*N+1), single ((i:ℤ)-N) (f ((i:ℤ)-N))

theorem paramSynth_coeff (N : ℕ) (f : ℤ → ℂ) (n : ℤ) :
    toRealSeq (paramSynth N f) n = if n.natAbs ≤ N then f n else 0 := by
  classical
  unfold paramSynth
  simp only [toRealSeq_finset_sum,toRealSeq_single]
  by_cases h : n.natAbs ≤ N
  · rw [ite_eq_left h, Finset.sum_eq_single (n+N).toNat]
    · have h₀ : ((n+N).toNat:ℤ)-N = n := by omega
      rw [h₀,ite_eq_left rfl]
    · intro i _ hi
      apply ite_eq_right
      omega
    · intro h'
      exact False.elim (h' (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    apply ite_eq_right
    have hi' := Finset.mem_range.mp hi
    omega

def rawAmbient : Ambient := WithLp.toLp 1 rawApprox

def rawProjected (i : Fin activeRows) : Parameters :=
  let (j,k) := headRow i
  paramSynth 120 (fun n =>
    analysisPhase j k * ((commonDenom:ℂ)⁻¹ * gauss (rawCoeff j k n).1 (rawCoeff j k n).2))

private theorem pairNeg_gauss (a : ℤ×ℤ) : gauss (-a.1) (-a.2) = -gauss a.1 a.2 := by
  simp only [gauss,Int.cast_neg]
  ring

private theorem symmetry_coeff_at_int (i : Fin activeRows) {n : ℤ} (hn : n.natAbs ≤ 120)
    (hp : mirrored (headRow i).1=true) :
    let (j,k) := headRow i
    rawCoeff j (-k) n = if sineLane j then (-(rawCoeff j k n).1,-(rawCoeff j k n).2)
      else rawCoeff j k n := by
  let m : Fin 241 := ⟨(n+120).toNat, by omega⟩
  have hm : (m.val:ℤ)-120 = n := by dsimp [m]; omega
  have hs := headSymmetryAt i m
  rcases h : headRow i with ⟨j,k⟩
  have hl : layout[i.val]! = (j,k) := h
  simp only [h] at hp
  unfold mirrored at hp
  have hj := of_decide_eq_true hp
  simpa [hl,hm,hj,sineLane] using hs

private theorem round_raw_zero (j : Fin 10) (k n : ℤ) (hn : ¬n.natAbs ≤ 120) :
    rawCoeff j k n = (0,0) := by
  have h := (raw_sizes j).2.1
  have h' : ¬(k.natAbs ≤ (raw j).k ∧ n.natAbs ≤ (raw j).n) :=
    fun he => hn (he.2.trans h)
  simp [rawCoeff,rawDimensions_at,h']

theorem extractLane_coeff (j : Fin 10) (k : ℤ) (f : Family) (n : ℤ) :
    toRealSeq (extractLane j k f) n =
    (((timeWeight k:ℝ):ℂ)*analysisPhase j k)*toRealSeq f (k,n) +
      (if doubleLane j k then (((timeWeight (-k):ℝ):ℂ)*analysisPhase j (-k))*toRealSeq f (-k,n)
      else 0) := by
  unfold extractLane
  dsimp
  split_ifs <;> simp [toRealSeq_add,toRealSeq_smul,selectTime_coeff]

private theorem phase_combine (j : Fin 10) (k : ℤ) (hk : k≠0) (a : ℤ×ℤ) :
    analysisPhase j (-k) * gauss (if sineLane j then -a.1 else a.1)
      (if sineLane j then -a.2 else a.2) =
    analysisPhase j k * gauss a.1 a.2 := by
  by_cases h : sineLane j=true
  · unfold analysisPhase
    by_cases hk' : k<0
    · have hneg : ¬ -k<0 := by omega
      simp only [h,hk',hneg,ite_true,ite_false,pairNeg_gauss]
      ring
    · have hneg : -k<0 := by omega
      simp only [h,hk',hneg,ite_true,ite_false,pairNeg_gauss]
      ring
  · simp [analysisPhase,h]

set_option maxHeartbeats 1000000 in
theorem compress_raw (i : Fin activeRows) :
    compress rawAmbient i = ((realHeadWeight i:ℝ):ℂ) • rawProjected i := by
  rw [compress_projection]
  apply ext_toRealSeq
  funext n
  rcases hrow : headRow i with ⟨j,k⟩
  unfold rawProjected realHeadWeight
  rw [hrow]
  change toRealSeq (extractLane j k (rawApprox j)) n =
    toRealSeq (((((if doubleLane j k then 2 else 1):ℝ) * timeWeight k:ℝ):ℂ) • _) n
  rw [extractLane_coeff, toRealSeq_smul, Pi.smul_apply,paramSynth_coeff]
  simp only [rawApprox_coeff]
  by_cases hn : n.natAbs ≤ 120
  · rw [ite_eq_left hn]
    by_cases hd : doubleLane j k = true
    · have hh : mirrored j=true ∧ k≠0 := by
        simpa only [doubleLane,Bool.and_eq_true,decide_eq_true_eq] using hd
      rw [ite_eq_left hd,ite_eq_left hd]
      have hsym := symmetry_coeff_at_int i hn (by simpa only [hrow] using hh.1)
      simp only [hrow] at hsym
      rw [hsym]
      rw [show timeWeight (-k) = timeWeight k by simp [timeWeight]]
      rw [show gauss (if sineLane j then (-(rawCoeff j k n).1,-(rawCoeff j k n).2)
                       else rawCoeff j k n).1
                 (if sineLane j then (-(rawCoeff j k n).1,-(rawCoeff j k n).2)
                       else rawCoeff j k n).2 =
            gauss (if sineLane j then -(rawCoeff j k n).1 else (rawCoeff j k n).1)
              (if sineLane j then -(rawCoeff j k n).2 else (rawCoeff j k n).2) by
              split_ifs <;> rfl]
      rw [show (((timeWeight k:ℝ):ℂ)*analysisPhase j (-k))*((commonDenom:ℂ)⁻¹*
          gauss (if sineLane j then -(rawCoeff j k n).1 else (rawCoeff j k n).1)
            (if sineLane j then -(rawCoeff j k n).2 else (rawCoeff j k n).2)) =
          ((timeWeight k:ℝ):ℂ)*(commonDenom:ℂ)⁻¹*
            (analysisPhase j (-k)*
             gauss (if sineLane j then -(rawCoeff j k n).1 else (rawCoeff j k n).1)
               (if sineLane j then -(rawCoeff j k n).2 else (rawCoeff j k n).2)) by ring,
          phase_combine j k hh.2]
      push_cast
      simp only [smul_eq_mul]
      ring
    · rw [ite_eq_right hd,ite_eq_right hd]
      push_cast
      simp only [smul_eq_mul]
      ring
  · rw [ite_eq_right hn,round_raw_zero j k n hn,round_raw_zero j (-k) n hn]
    simp [gauss]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
