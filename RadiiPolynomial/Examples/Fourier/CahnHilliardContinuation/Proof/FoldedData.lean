import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FoldedRows
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.WitnessMass

/-! The checked numerical tables as finite folded spatial vectors. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem mem_int_interval (a : ℤ) (r : ℕ) :
    a ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) ↔ a.natAbs ≤ r := by
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
  exact_mod_cast (Iff.rfl : a.natAbs ≤ r ↔ a.natAbs ≤ r)

private theorem rawBox_abs (k n m : ℤ) :
    (k,n,m) ∈ rawWitnessBox ↔ k.natAbs≤60 ∧ n.natAbs≤74 ∧ m.natAbs≤74 := by
  simp only [rawWitnessBox, Finset.mem_product]
  exact and_congr (mem_int_interval k 60)
    (and_congr (mem_int_interval n 74) (mem_int_interval m 74))

private theorem tailBox_abs (k n m : ℤ) :
    (k,n,m) ∈ rawTailBox ↔ (k.natAbs≤60 ∧ 20<k.natAbs) ∧ n.natAbs≤74 ∧ m.natAbs≤74 := by
  simp only [rawTailBox, Finset.mem_product, Finset.mem_filter]
  exact and_congr (and_congr (mem_int_interval k 60) Iff.rfl)
    (and_congr (mem_int_interval n 74) (mem_int_interval m 74))

private theorem headBox_abs (k n m : ℤ) :
    (k,n,m) ∈ headWitnessBox ↔ k.natAbs≤20 ∧ n.natAbs≤98 ∧ m.natAbs≤98 := by
  simp only [headWitnessBox, Finset.mem_product]
  exact and_congr (mem_int_interval k 20)
    (and_congr (mem_int_interval n 98) (mem_int_interval m 98))

private theorem allRawWitness_coeff (k n m : ℤ) :
    toRealSeq allRawWitness (k,n,m) = (rawCoeff k n m : ℂ)/rawDenom := by
  simp only [allRawWitness, ofRationalTable_coeff, rawBox_abs]
  by_cases h : k.natAbs≤60 ∧ n.natAbs≤74 ∧ m.natAbs≤74
  · rw [ite_eq_left h]
    simp only [Rat.cast_div,Rat.cast_intCast,Complex.ofReal_div,Complex.ofReal_intCast]
  · simp [h, rawCoeff]

private theorem rawTailWitness_coeff (k n m : ℤ) :
    toRealSeq rawTailWitness (k,n,m) =
      if 20<k.natAbs then (rawCoeff k n m : ℂ)/rawDenom else 0 := by
  simp only [rawTailWitness, ofRationalTable_coeff, tailBox_abs, tailWitnessAt]
  by_cases hk : 20<k.natAbs
  · rw [ite_eq_left hk]
    by_cases h : k.natAbs≤60 ∧ n.natAbs≤74 ∧ m.natAbs≤74
    · have hh : (k.natAbs≤60 ∧ 20<k.natAbs) ∧ n.natAbs≤74 ∧ m.natAbs≤74 := ⟨⟨h.1,hk⟩,h.2⟩
      rw [ite_eq_left hh]
      simp only [Rat.cast_div,Rat.cast_intCast,Complex.ofReal_div,Complex.ofReal_intCast]
    · simp [hk, h, rawCoeff]
  · simp [hk]

private theorem headWitness_coeff (k n m : ℤ) :
    toRealSeq headWitness (k,n,m) = (headCoeff k.natAbs n m : ℂ)/(rawDenom*scale:ℤ) := by
  simp only [headWitness, ofRationalTable_coeff, headWitnessAt, headBox_abs]
  by_cases h : k.natAbs≤20 ∧ n.natAbs≤98 ∧ m.natAbs≤98
  · rw [ite_eq_left h]
    simp only [Rat.cast_div, Rat.cast_intCast, Complex.ofReal_div, Complex.ofReal_intCast]
  · simp [h, headCoeff]

private theorem even_rawCoeff (k n m : ℤ) :
    rawCoeff ((k.natAbs : ℕ):ℤ) n m = rawCoeff k n m := by simp [rawCoeff, Int.natAbs_abs]

set_option maxRecDepth 2048 in
theorem rawWitness_folded :
    allRawWitness = (rawDenom:ℂ)⁻¹ • assembleRows 20 rawParamRow + rawTailWitness := by
  apply ext_toRealSeq
  funext z
  rcases z with ⟨k,n,m⟩
  rw [allRawWitness_coeff, toRealSeq_add, Pi.add_apply, toRealSeq_smul, Pi.smul_apply,
    assembleRows_coeff 20 rawParamRow _ rawParamRow_flattened, rawTailWitness_coeff]
  simp only [even_rawCoeff]
  by_cases h : k.natAbs ≤ 20
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), add_zero, smul_eq_mul]
    ring
  · simp [h,lt_of_not_ge h,div_eq_mul_inv,mul_comm]

set_option maxRecDepth 2048 in
theorem headWitness_folded :
    headWitness = ((rawDenom*scale:ℤ):ℂ)⁻¹ • assembleRows 20 headPolynomialRow := by
  apply ext_toRealSeq
  funext z
  rcases z with ⟨k,n,m⟩
  rw [headWitness_coeff, toRealSeq_smul, Pi.smul_apply,
    assembleRows_coeff 20 headPolynomialRow _ headPolynomialRow_flattened]
  by_cases h : k.natAbs ≤ 20
  · rw [ite_eq_left h, smul_eq_mul]
    ring
  · simp [h, headCoeff]

theorem rawTail_zeroHead (n : Grid) (hn : n.1.natAbs≤20) :
    toRealSeq rawTailWitness n = 0 := by
  rcases n with ⟨k,p,q⟩
  exact (rawTailWitness_coeff k p q).trans (ite_eq_right (not_lt_of_ge hn))

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
