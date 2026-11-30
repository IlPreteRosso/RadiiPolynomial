import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RawArrayCoeffs

/-! Identify the center array in the packed cubic with the snapped
Fourier–Chebyshev center in the actual coefficient space. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem centerArray_at (i : Index) (hn : i.2.1 < 149) (hm : i.2.2 < 149)
    (hi : address 149 i < rawSlot 40 48 48 + 1) :
    centerArray[address 149 i]?.getD 0 =
      if i.2.1 ≤ 48 ∧ i.2.2 ≤ 48 then
        centerInt ((i.1:ℤ)-20) ((i.2.1:ℤ)-24) ((i.2.2:ℤ)-24) else 0 := by
  have hcoords : rawCoords (address 149 i) = i :=
    unaddress_address (by decide : 0 < 149) i hn hm
  simp [centerArray, hi, hcoords]

private theorem modeBox_at (k n m : ℤ) :
    (k,n,m) ∈ modeBox ↔
      (-20 ≤ k ∧ k ≤ 20) ∧ (-24 ≤ n ∧ n ≤ 24) ∧ (-24 ≤ m ∧ m ≤ 24) := by
  simp [modeBox]

set_option maxRecDepth 1024 in
theorem realized_center_coeff (n : Grid) :
    toRealSeq (realizedShift (20,24,24) rawCenter3) n =
      if n ∈ modeBox then (centerInt n.1 n.2.1 n.2.2 : ℂ) else 0 := by
  rcases n with ⟨k,n,m⟩
  simp only [modeBox_at]
  change toRealSeq (realizedShift (20,24,24) (arrayPoly 149 centerArray)) (k,n,m) = _
  rw [signed_array_coeff (by decide)]
  by_cases h : (-20 ≤ k ∧ k ≤ 20) ∧ (-24 ≤ n ∧ n ≤ 24) ∧ (-24 ≤ m ∧ m ≤ 24)
  · rw [ite_eq_left h]
    have hp : 0 ≤ k+20 ∧ 0 ≤ n+24 ∧ 0 ≤ m+24 := by omega
    have hp0 : nonnegAxes (((k,n,m):Grid)+((20,24,24):Grid)) := hp
    rw [ite_eq_left hp0]
    let i : Index := ((k+20).toNat, (n+24).toNat, (m+24).toNat)
    have h₁ : i.1 ≤ 40 := by dsimp [i]; omega
    have h₂ : i.2.1 ≤ 48 := by dsimp [i]; omega
    have h₃ : i.2.2 ≤ 48 := by dsimp [i]; omega
    have h₂' : i.2.1 < 149 := by omega
    have h₃' : i.2.2 < 149 := by omega
    have hsz : address 149 i < rawSlot 40 48 48 + 1 := by
      change i.2.1+149*(i.2.2+149*i.1)<48+149*(48+149*40)+1
      omega
    change (if i.2.1 < 149 ∧ i.2.2 < 149 then (centerArray[address 149 i]?.getD 0 : ℂ) else 0) = _
    rw [ite_eq_left ⟨h₂',h₃'⟩, centerArray_at i h₂' h₃' hsz, ite_eq_left ⟨h₂,h₃⟩]
    simp [i, Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2.1,
      Int.toNat_of_nonneg hp.2.2]
  · rw [ite_eq_right h]
    by_cases hp0 : nonnegAxes (((k,n,m):Grid)+((20,24,24):Grid))
    · rw [ite_eq_left hp0]
      have hp : 0 ≤ k+20 ∧ 0 ≤ n+24 ∧ 0 ≤ m+24 := hp0
      let i : Index := ((k+20).toNat, (n+24).toNat, (m+24).toNat)
      change (if i.2.1 < 149 ∧ i.2.2 < 149 then (centerArray[address 149 i]?.getD 0 : ℂ) else 0) = 0
      split
      · rename_i hb
        by_cases hs : address 149 i < rawSlot 40 48 48 + 1
        · rw [centerArray_at i hb.1 hb.2 hs]
          have hnm : ¬(i.2.1 ≤ 48 ∧ i.2.2 ≤ 48) := by
            change i.2.1 + 149*(i.2.2+149*i.1) < 48+149*(48+149*40)+1 at hs
            dsimp [i] at *
            omega
          simp [hnm]
        · have hnone : centerArray[address 149 i]? = none := by
            simp [centerArray]
            omega
          simp [hnone]
      · rfl
    · rw [ite_eq_right hp0]

theorem snapApproximation_coeff (n : Grid) :
    toRealSeq snapApproximation n =
      if n ∈ modeBox then ((((centerInt n.1 n.2.1 n.2.2 : ℚ)/scale : ℚ) : ℝ) : ℂ)
      else 0 := by
  rw [snapApproximation, toRealSeq_finset_sum]
  simp only [toRealSeq_single]
  simp

theorem rawCenter_realizes : realizedShift (20,24,24) rawCenter3 =
    (scale : ℂ) • snapApproximation := by
  apply ext_toRealSeq
  funext n
  rw [realized_center_coeff, toRealSeq_smul, Pi.smul_apply, snapApproximation_coeff]
  split
  · simp only [smul_eq_mul, Rat.cast_div, Rat.cast_intCast, Complex.ofReal_div, Complex.ofReal_intCast]
    have hD : (scale : ℂ) ≠ 0 := by norm_num [scale]
    field_simp
  · simp

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
