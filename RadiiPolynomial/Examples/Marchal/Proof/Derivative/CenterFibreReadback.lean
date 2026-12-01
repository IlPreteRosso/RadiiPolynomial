import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization

/-! Parameter evaluation reads the actual regenerated centre lane
for every fixed Fourier mode. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem selectTime_regenerated (j : Fin 10) (k : ℤ) (hk : k.natAbs ≤ 70) :
    selectTime k (regenerated j)=paramSynth 20 (fun n => nominal j (k,n)) := by
  apply ext_toRealSeq
  funext n
  rw [selectTime_coeff,regenerated_coeff,paramSynth_coeff]
  simp [indexed_iff_abs,hk]

theorem selectTime_regenerated_outside (j : Fin 10) (k : ℤ) (hk : 70<k.natAbs) :
    selectTime k (regenerated j)=0 := by
  apply ext_toRealSeq
  funext n
  rw [selectTime_coeff,regenerated_coeff,toRealSeq_zero,Pi.zero_apply]
  simp [indexed_iff_abs,not_le_of_gt hk]

theorem parameterValue_single (θ : ℝ) (n : ℤ) (c : ℂ) :
    parameterValue θ (single n c)=c*phase θ n := by
  rw [single_smul,map_smul,parameterValue,liftCLM_single,smul_eq_mul]
  simp

theorem partialEval_regenerated_coeff (θ : ℝ) (j : Fin 10) (k : ℤ) :
    toRealSeq (partialEval θ (regenerated j)) k =
      if k.natAbs ≤ 70 then
        ∑ n ∈ Finset.range 41, nominal j (k,(n:ℤ)-20)*phase θ ((n:ℤ)-20)
      else 0 := by
  rw [partialEval_coefficient]
  by_cases hk : k.natAbs ≤ 70
  · rw [ite_eq_left hk,selectTime_regenerated _ _ hk,paramSynth,map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [parameterValue_single]
    simp [Nat.cast_ofNat]
  · rw [ite_eq_right hk,selectTime_regenerated_outside _ _ (by omega),map_zero]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
