import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.RationalTable

/-! The signed integer l¹ sums of the actual finite witnesses, interpreted
in the coefficient-space norm. No parameter-symmetry factor is omitted. -/

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
set_option maxRecDepth 2048
open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

def headWitnessBox : Finset Grid :=
  Finset.Icc (-20 : ℤ) 20 ×ˢ (Finset.Icc (-98 : ℤ) 98 ×ˢ Finset.Icc (-98 : ℤ) 98)

def rawTailBox : Finset Grid :=
  (Finset.Icc (-60 : ℤ) 60).filter (fun k => 20 < k.natAbs) ×ˢ
    (Finset.Icc (-74 : ℤ) 74 ×ˢ Finset.Icc (-74 : ℤ) 74)

def headWitnessAt (n : Grid) : ℤ :=
  headCoeff n.1.natAbs n.2.1 n.2.2

def tailWitnessAt (n : Grid) : ℤ :=
  rawCoeff n.1 n.2.1 n.2.2

def headWitness : Family :=
  ofRationalTable headWitnessBox (fun n => (headWitnessAt n : ℚ)/((rawDenom*scale : ℤ) : ℚ))

def rawTailWitness : Family := ofRationalTable rawTailBox (fun n => (tailWitnessAt n : ℚ)/rawDenom)

private theorem headMass :
    (((∑ n ∈ headWitnessBox, |headWitnessAt n| : ℤ) : ℚ) / ((rawDenom*scale : ℤ) : ℚ)) ≤
      (11104/10^9 : ℚ) := by native_decide

private theorem tailMass :
    (((∑ n ∈ rawTailBox, |tailWitnessAt n| : ℤ) : ℚ) / rawDenom) ≤
      (1/10^10 : ℚ) := by native_decide

theorem headWitness_bound : ‖headWitness‖ ≤ ((11104/10^9 : ℚ) : ℝ) :=
  fixedDiv_norm_le headWitnessBox headWitnessAt (d := rawDenom*scale)
    (r := 11104/10^9) (by norm_num [scale, rawDenom]) headMass

theorem rawTailWitness_bound : ‖rawTailWitness‖ ≤ ((1/10^10 : ℚ) : ℝ) :=
  fixedDiv_norm_le rawTailBox tailWitnessAt (d := rawDenom)
    (r := 1/10^10) (by norm_num [scale, rawDenom]) tailMass

/-- The explicit reference displacement uses the head witness and a
diagonal tail of norm at most one. -/
theorem referenceWitness_bound (T : Family →L[ℂ] Family) (hT : ‖T‖ ≤ 1) :
    ‖headWitness + T rawTailWitness‖ ≤ 0.000011105 := by
  have hT' : ‖rawTailWitness‖ ≤ 1/10^10 := by
    have he : (((1/10^10 : ℚ) : ℝ)) = 1/10^10 := by norm_num
    exact he ▸ rawTailWitness_bound
  have hh : ‖headWitness‖ ≤ 0.000011104 := by
    have he : (((11104/10^9 : ℚ) : ℝ)) = 0.000011104 := by norm_num
    exact he ▸ headWitness_bound
  have ht := (ContinuousLinearMap.le_opNorm T rawTailWitness).trans
    (mul_le_mul hT hT' (norm_nonneg _) zero_le_one)
  linarith [norm_add_le headWitness (T rawTailWitness)]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
