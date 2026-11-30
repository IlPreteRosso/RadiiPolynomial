import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.MultiplierData
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ShiftDecode

/-! Read every signed coefficient of the actual snapped cubic derivative
multiplier from its exact integer table. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem multiplierArray_at (i : Index) (hk : i.1≤80)
    (hn : i.2.1<101) (hm : i.2.2<101) :
    dArray[address 101 i]?.getD 0 =
      derivativeCoeff ((i.1:ℤ)-40) ((i.2.1:ℤ)-50) ((i.2.2:ℤ)-50) := by
  have hi : address 101 i < 81*101*101 := by
    change i.2.1+101*(i.2.2+101*i.1)<81*101*101
    omega
  have hd : dCoords (address 101 i) = i :=
    unaddress_address (by decide) i hn hm
  simp [dArray,hi,hd]

private theorem outside_multiplier (k n m : ℤ)
    (h : ¬((-40 ≤ k ∧ k ≤ 40) ∧ (-50 ≤ n ∧ n≤50) ∧ (-50 ≤ m ∧ m ≤ 50))) :
    derivativeCoeff k n m=0 := by
  have he : ¬(k.natAbs≤40 ∧ n.natAbs≤50 ∧ m.natAbs≤50) := by
    intro h'
    have hk := Int.natCast_natAbs k
    have hn := Int.natCast_natAbs n
    have hm := Int.natCast_natAbs m
    apply h
    exact ⟨abs_le.mp (by omega : |k|≤40),abs_le.mp (by omega : |n|≤50),
      abs_le.mp (by omega : |m|≤50)⟩
  simp only [derivativeCoeff,ite_eq_right he]

set_option maxRecDepth 4096 in
private theorem realizedMultiplierAt (k n m : ℤ) :
    toRealSeq (realizedShift (40,50,50) multiplierTable3) (k,n,m) =
      (derivativeCoeff k n m : ℂ) := by
  rw [multiplierTable3,signed_array_coeff (by decide)]
  by_cases h : (-40 ≤ k ∧ k ≤ 40) ∧ (-50 ≤ n ∧ n≤50) ∧ (-50 ≤ m ∧ m ≤ 50)
  · have hp : 0≤k+40 ∧ 0≤n+50 ∧ 0≤m+50 := by omega
    have hp0 : nonnegAxes (((k,n,m):Grid)+(40,50,50)) := hp
    rw [ite_eq_left hp0]
    let i : Index := ((k+40).toNat,(n+50).toNat,(m+50).toNat)
    have hk' : i.1≤80 := by dsimp [i]; omega
    have hn' : i.2.1<101 := by dsimp [i]; omega
    have hm' : i.2.2<101 := by dsimp [i]; omega
    change (if i.2.1<101 ∧ i.2.2<101 then (dArray[address 101 i]?.getD 0:ℂ) else 0)=_
    rw [ite_eq_left ⟨hn',hm'⟩,multiplierArray_at i hk' hn' hm']
    simp [i,Int.toNat_of_nonneg hp.1,Int.toNat_of_nonneg hp.2.1,Int.toNat_of_nonneg hp.2.2]
  · rw [outside_multiplier k n m h,Int.cast_zero]
    by_cases hp0 : nonnegAxes (((k,n,m):Grid)+(40,50,50))
    · rw [ite_eq_left hp0]
      have hp : 0≤k+40 ∧ 0≤n+50 ∧ 0≤m+50 := hp0
      let i : Index := ((k+40).toNat,(n+50).toNat,(m+50).toNat)
      change (if i.2.1<101 ∧ i.2.2<101 then (dArray[address 101 i]?.getD 0:ℂ) else 0)=0
      split
      · rename_i hw
        have hi : 80 < i.1 := by
          dsimp [i] at hw ⊢
          omega
        have ha : 81*101*101 ≤ address 101 i := by
          change 81 * 101 * 101 ≤ i.2.1 + 101 * (i.2.2 + 101 * i.1)
          omega
        have he : dArray[address 101 i]? = none := by simp [dArray,ha]
        simp [he]
      · rfl
    · rw [ite_eq_right hp0]

theorem multiplierSnap_coeff (k n m : ℤ) :
    toRealSeq (multiplier snapApproximation) (k,n,m) =
      (derivativeCoeff k n m:ℂ)/derivativeDenom := by
  have h := congrArg (fun u : Family => toRealSeq u (k,n,m)) multiplierTable_realizes
  rw [realizedMultiplierAt,toRealSeq_smul,Pi.smul_apply,smul_eq_mul] at h
  have hD : (derivativeDenom:ℂ)≠0 := by norm_num [derivativeDenom,scale]
  apply (eq_div_iff hD).mpr
  rw [mul_comm]
  exact h.symm

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
