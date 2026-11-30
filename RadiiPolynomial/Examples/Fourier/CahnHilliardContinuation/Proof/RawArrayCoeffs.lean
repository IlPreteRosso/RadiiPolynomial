import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ShiftDecode
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RawBox
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapBounds
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RationalTable

/-! The actual decoded raw table as a signed family, and its parameter and
spatial mode faces. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

def rawWitnessBox : Finset Grid :=
  Finset.Icc (-60 : ℤ) 60 ×ˢ (Finset.Icc (-74 : ℤ) 74 ×ˢ Finset.Icc (-74 : ℤ) 74)

def allRawWitness : Family := ofRationalTable rawWitnessBox (fun n => (rawCoeff n.1 n.2.1 n.2.2 : ℚ)/rawDenom)

private theorem signed_box_at (k n m : ℤ) :
    (k,n,m) ∈ rawWitnessBox ↔
      (-60 ≤ k ∧ k ≤ 60) ∧ (-74 ≤ n ∧ n ≤ 74) ∧ (-74 ≤ m ∧ m ≤ 74) := by
  simp [rawWitnessBox]

private theorem rawArray_at (i : Index) (hi : i.1 ≤ 120) (hn : i.2.1 ≤ 148)
    (hm : i.2.2 ≤ 148) :
    rawArray[address 149 i]?.getD 0 =
      rawCoeff ((i.1:ℤ)-60) ((i.2.1:ℤ)-74) ((i.2.2:ℤ)-74) := by
  have he := unaddress_address (by decide : 0 < 149) i (Nat.lt_succ_of_le hn) (Nat.lt_succ_of_le hm)
  have hab : address 149 i < 121*149*149 := by
    change i.2.1+149*(i.2.2+149*i.1)<121*149*149
    omega
  have hcoords : rawCoords (address 149 i) = i := he
  simp [rawArray, hab, hcoords]

attribute [local irreducible] rawArray rawCoeff

set_option maxRecDepth 4096 in
theorem realized_raw_coeff (n : Grid) :
    toRealSeq (realizedShift (60,74,74) rawTable3) n =
      if n ∈ rawWitnessBox then (rawCoeff n.1 n.2.1 n.2.2 : ℂ) else 0 := by
  rcases n with ⟨k,n,m⟩
  simp only [signed_box_at]
  change toRealSeq (realizedShift (60,74,74) (arrayPoly 149 rawArray)) (k,n,m) = _
  rw [signed_array_coeff (by decide)]
  by_cases h : (-60 ≤ k ∧ k ≤ 60) ∧ (-74 ≤ n ∧ n ≤ 74) ∧ (-74 ≤ m ∧ m ≤ 74)
  · rw [ite_eq_left h]
    have hp : 0 ≤ k+60 ∧ 0 ≤ n+74 ∧ 0 ≤ m+74 := by omega
    have hp0 : nonnegAxes (((k,n,m):Grid)+((60,74,74):Grid)) := hp
    rw [ite_eq_left hp0]
    let i : Index := ((k+60).toNat, (n+74).toNat, (m+74).toNat)
    have h₁ : i.1 ≤ 120 := by dsimp [i]; omega
    have h₂ : i.2.1 ≤ 148 := by dsimp [i]; omega
    have h₃ : i.2.2 ≤ 148 := by dsimp [i]; omega
    change (if i.2.1 < 149 ∧ i.2.2 < 149 then (rawArray[address 149 i]?.getD 0 : ℂ) else 0) = _
    rw [ite_eq_left ⟨Nat.lt_succ_of_le h₂,Nat.lt_succ_of_le h₃⟩, rawArray_at i h₁ h₂ h₃]
    simp [i, Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2.1,
      Int.toNat_of_nonneg hp.2.2]
  · rw [ite_eq_right h]
    by_cases hp0 : nonnegAxes (((k,n,m):Grid)+((60,74,74):Grid))
    · rw [ite_eq_left hp0]
      have hp : 0 ≤ k+60 ∧ 0 ≤ n+74 ∧ 0 ≤ m+74 := hp0
      let i : Index := ((k+60).toNat, (n+74).toNat, (m+74).toNat)
      change (if i.2.1 < 149 ∧ i.2.2 < 149 then (rawArray[address 149 i]?.getD 0 : ℂ) else 0) = 0
      split
      · rename_i hb
        have h₁ : 120 < i.1 := by
          dsimp [i] at hb ⊢
          omega
        have hsize : 121*149*149 ≤ address 149 i := by
          change 121*149*149 ≤ i.2.1+149*(i.2.2+149*i.1)
          omega
        have hnone : rawArray[address 149 i]? = none := by
          simp [rawArray,hsize]
        simp [hnone]
      · rfl
    · rw [ite_eq_right hp0]

theorem rawTable_realizes : realizedShift (60,74,74) rawTable3 =
    (rawDenom : ℂ) • allRawWitness := by
  apply ext_toRealSeq
  funext n
  rw [realized_raw_coeff, toRealSeq_smul, Pi.smul_apply, allRawWitness, ofRationalTable_coeff]
  split
  · simp only [smul_eq_mul, Rat.cast_div, Rat.cast_intCast,
      Complex.ofReal_div, Complex.ofReal_intCast]
    have hD : (rawDenom : ℂ) ≠ 0 := by norm_num [rawDenom, scale]
    field_simp
  · simp

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
