import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.CenteredData
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FrequencyRounding

/-! The actual reshaped Laplacian in the signed raw residual. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem modeBox_abs (n : Grid) :
    n ∈ modeBox ↔ n.1.natAbs ≤ 20 ∧ n.2.1.natAbs ≤ 24 ∧ n.2.2.natAbs ≤ 24 := by
  show n ∈ modeBox ↔ _
  simp only [modeBox, Finset.mem_product, Finset.mem_Icc]
  rcases n with ⟨k,n,m⟩
  change ((-20≤k ∧ k≤20) ∧ (-24≤n ∧ n≤24) ∧ (-24≤m ∧ m≤24)) ↔
    k.natAbs ≤ 20 ∧ n.natAbs ≤ 24 ∧ m.natAbs ≤ 24
  have hk := Int.natCast_natAbs k
  have hn := Int.natCast_natAbs n
  have hm := Int.natCast_natAbs m
  constructor
  · intro h
    have hk' := abs_le.mpr h.1
    have hn' := abs_le.mpr h.2.1
    have hm' := abs_le.mpr h.2.2
    omega
  · intro h
    have hk' : |k| ≤ 20 := by omega
    have hn' : |n| ≤ 24 := by omega
    have hm' : |m| ≤ 24 := by omega
    exact ⟨abs_le.mp hk',abs_le.mp hn',abs_le.mp hm'⟩

private theorem centerInt_outside (n : Grid) (h : n ∉ modeBox) :
    centerInt n.1 n.2.1 n.2.2 = 0 := by
  have h' : ¬(n.1.natAbs ≤ 20 ∧ n.2.1.natAbs ≤ 24 ∧ n.2.2.natAbs ≤ 24) :=
    fun hh => h ((modeBox_abs n).mpr hh)
  rw [centerInt, centerCoefficient, ite_eq_right h', snap, zero_mul, zero_add]
  apply Int.floor_eq_iff.mpr
  norm_num

private theorem primitive_neg (x : ℤ) : Int.neg x = -x := rfl

def lapNumerator (n : Grid) : ℤ :=
  -(piSquareNum * n.1^2 * centerInt n.1 n.2.1 n.2.2*640*scale)

private theorem lapArray_at (i : Index) (hn : i.2.1 < 149) (hm : i.2.2 < 149)
    (hi : address 149 i < rawSlot 80 98 98 + 1) :
    lapArray[address 149 i]?.getD 0 = lapNumerator (natGrid i - (60,74,74)) := by
  have hcoords : rawCoords (address 149 i) = i :=
    unaddress_address (by decide : 0 < 149) i hn hm
  simp [lapArray, hi, hcoords, lapNumerator, natGrid, primitive_neg]

set_option maxRecDepth 4096 in
theorem realized_lap_coeff (n : Grid) :
    toRealSeq (realizedShift (60,74,74) rawLap3) n = (lapNumerator n : ℂ) := by
  rcases n with ⟨k,n,m⟩
  change toRealSeq (realizedShift (60,74,74) (arrayPoly 149 lapArray)) (k,n,m) = _
  rw [signed_array_coeff (by decide)]
  by_cases h : (k,n,m) ∈ modeBox
  · have hb : (-20 ≤ k ∧ k ≤20) ∧ (-24 ≤n ∧ n≤24) ∧ (-24≤m ∧ m≤24) := by
      simpa [modeBox] using h
    have hp : 0 ≤ k+60 ∧ 0 ≤ n+74 ∧ 0 ≤ m+74 := by omega
    have hp0 : nonnegAxes (((k,n,m):Grid)+((60,74,74):Grid)) := hp
    rw [ite_eq_left hp0]
    let i : Index := ((k+60).toNat, (n+74).toNat, (m+74).toNat)
    have h₁ : i.1 ≤ 80 := by dsimp [i]; omega
    have h₂ : i.2.1 ≤ 98 := by dsimp [i]; omega
    have h₃ : i.2.2 ≤ 98 := by dsimp [i]; omega
    have h₂' : i.2.1 < 149 := by omega
    have h₃' : i.2.2 < 149 := by omega
    have hsz : address 149 i < rawSlot 80 98 98 + 1 := by
      change i.2.1+149*(i.2.2+149*i.1)<98+149*(98+149*80)+1
      omega
    change (if i.2.1 < 149 ∧ i.2.2 < 149 then (lapArray[address 149 i]?.getD 0 : ℂ) else 0) = _
    have he : natGrid i - (60,74,74) = (k,n,m) := by
      simp [i,natGrid,Int.toNat_of_nonneg hp.1,Int.toNat_of_nonneg hp.2.1,Int.toNat_of_nonneg hp.2.2]
    rw [ite_eq_left ⟨h₂',h₃'⟩, lapArray_at i h₂' h₃' hsz, he]
  · have hz : lapNumerator (k,n,m) = 0 := by
      simp [lapNumerator, centerInt_outside _ h]
    rw [hz, Int.cast_zero]
    by_cases hp0 : nonnegAxes (((k,n,m):Grid)+((60,74,74):Grid))
    · rw [ite_eq_left hp0]
      have hp : 0 ≤ k+60 ∧ 0 ≤ n+74 ∧ 0 ≤ m+74 := hp0
      let i : Index := ((k+60).toNat, (n+74).toNat, (m+74).toNat)
      change (if i.2.1 < 149 ∧ i.2.2 < 149 then (lapArray[address 149 i]?.getD 0 : ℂ) else 0) = 0
      split
      · rename_i hb
        by_cases hs : address 149 i < rawSlot 80 98 98 + 1
        · have he : natGrid i - (60,74,74) = (k,n,m) := by
            simp [i,natGrid,Int.toNat_of_nonneg hp.1,Int.toNat_of_nonneg hp.2.1,Int.toNat_of_nonneg hp.2.2]
          rw [lapArray_at i hb.1 hb.2 hs, he, hz, Int.cast_zero]
        · have hnone : lapArray[address 149 i]? = none := by
            simp [lapArray]
            omega
          simp [hnone]
      · rfl
    · rw [ite_eq_right hp0]

-- The normalized diagonal witness is enough for the subsequent raw realization.
theorem lapNumerator_realizes_as (X : Family)
    (hX : ∀ n : Grid, toRealSeq X n = ((lapNumerator n : ℤ) : ℂ) / rawDenom) :
    realizedShift (60,74,74) rawLap3 = (rawDenom : ℂ) • X := by
  apply ext_toRealSeq
  funext n
  rw [realized_lap_coeff, toRealSeq_smul, Pi.smul_apply, hX, smul_eq_mul]
  have hD : (rawDenom : ℂ) ≠ 0 := by norm_num [rawDenom, scale]
  field_simp

set_option maxRecDepth 2048 in
theorem lapChart_realizes :
    realizedShift (60,74,74) rawLap3 =
      (rawDenom:ℂ) • boundedLaplacian piSquareQ snapApproximation := by
  apply lapNumerator_realizes_as
  intro n
  rw [boundedLaplacian_coeff, snapApproximation_coeff]
  by_cases h : n ∈ modeBox
  · rw [ite_eq_left h, ite_eq_left ((modeBox_abs n).mp h).1]
    simp only [lapNumerator, piSquareQ, rawDenom, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Complex.ofReal_div, Complex.ofReal_intCast,
      Rat.cast_div, Rat.cast_intCast]
    have hS : (scale:ℂ) ≠ 0 := by norm_num [scale]
    field_simp [hS]
  · rw [ite_eq_right h]
    have h' := centerInt_outside n h
    simp [lapNumerator, h']

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
