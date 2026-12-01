import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnapOperator
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.ParameterColumns

/-! Atom formulas for the snapped inverse. These separate its finite
parameter multipliers from the rational inverse-Laplacian tail. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

def snappedAt (j : ℕ) (n : Grid) : ℚ :=
  (inverseInt n.1.natAbs j n.2.1 n.2.2 : ℚ)/scale/(if j=0 then 1 else 2)

def snappedColumn (j : ℕ) : Family := ofRationalTable modeBox (snappedAt j)

private theorem inverseFiniteColumn_coord (j : ℕ) (n : Grid) :
    toRealSeq (inverseFiniteColumn j) n =
      if n ∈ modeBox then
        (((inverseCoefficient n.1.natAbs j n.2.1.natAbs n.2.2.natAbs /
          (if j=0 then 1 else 2) : ℚ) : ℝ) : ℂ) else 0 := by
  rw [inverseFiniteColumn, toRealSeq_finset_sum]
  simp only [toRealSeq_single, Finset.sum_ite_eq]
  split <;> rfl

private theorem recovered_column (j : ℕ) :
    inverseFiniteColumn j - headCorrection j = snappedColumn j := by
  apply ext_toRealSeq
  funext n
  rw [toRealSeq_sub, Pi.sub_apply, inverseFiniteColumn_coord, headCorrection, snappedColumn,
    ofRationalTable_coeff, ofRationalTable_coeff]
  split
  · simp only [headDiffAt, snappedAt, Rat.cast_div, Rat.cast_sub, Complex.ofReal_div,
      Complex.ofReal_sub]
    rw [sub_div, sub_sub_cancel]
  · simp

private theorem inverse_atom_head (n : Grid) (hn : n.1.natAbs ≤ 20) :
    regeneratedInverse (familyAtom n) = inverseFiniteColumn n.1.natAbs * familyAtom (0,n.2) := by
  rw [regeneratedInverse, liftCLM_single, one_smul]
  change (if n.1.natAbs ≤ 20 then inverseFiniteColumn n.1.natAbs * familyAtom (0,n.2)
    else inverseLaplacianTail 20 (familyAtom n)) = _
  rw [ite_eq_left hn]

set_option maxRecDepth 2048 in
theorem snappedInverse_atom_head (n : Grid) (hn : n.1.natAbs ≤ 20) :
    snappedInverse (familyAtom n) = snappedColumn n.1.natAbs * familyAtom (0,n.2) := by
  rw [snappedInverse, sub_apply, inverse_atom_head n hn, inverseCorrection, liftCLM_single,
    one_smul, correctionColumn, ite_eq_left hn, ← sub_mul, recovered_column]

private theorem original_tail_atom (n : Grid) (hn : 20 < n.1.natAbs) :
    regeneratedInverse (familyAtom n) = lapRescale n.1 • familyAtom n := by
  rw [regeneratedInverse_eq_tail]
  · rw [inverseLaplacianTail, diagCLM_single, ite_eq_left hn, mul_one, single_smul]
  · intro k hk
    rw [toRealSeq_single, ite_eq_right]
    intro h
    subst k
    omega

def snappedTailSymbol (n : Grid) : ℂ :=
  if 20 < n.1.natAbs then (((-(piSquareQ * (n.1:ℝ)^2))⁻¹ : ℝ) : ℂ) else 0

private theorem snappedTailSymbol_bound (n : Grid) : ‖snappedTailSymbol n‖ ≤ 1 := by
  unfold snappedTailSymbol
  split_ifs with h
  · have hk : n.1 ≠ 0 := by intro hh; simp [hh] at h
    have hk' := intSquare_ge_one n.1 hk
    have hh : 1 ≤ piSquareQ * (n.1:ℝ)^2 :=
      by simpa using mul_le_mul piSquareQ_ge_one hk' (by norm_num) (zero_le_one.trans piSquareQ_ge_one)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_neg, abs_of_nonneg (zero_le_one.trans hh)]
    exact (inv_le_one₀ (zero_lt_one.trans_le hh)).2 hh
  · simp

def snappedTail : Family →L[ℂ] Family :=
  diagCLM snappedTailSymbol 1 snappedTailSymbol_bound

theorem snappedTail_norm : ‖snappedTail‖ ≤ 1 :=
  norm_diagCLM_le _ _ _ zero_le_one

theorem snappedInverse_atom_tail (n : Grid) (hn : 20 < n.1.natAbs) :
    snappedInverse (familyAtom n) = snappedTail (familyAtom n) := by
  rw [snappedInverse, sub_apply, original_tail_atom n hn, inverseCorrection, liftCLM_single,
    one_smul, correctionColumn, ite_eq_right (not_le_of_gt hn), single_smul, ← sub_smul,
    snappedTail, diagCLM_single, mul_one, single_smul, snappedTailSymbol, ite_eq_left hn]
  congr 1
  have hn' : n.1 ≠ 0 := by intro hh; simp [hh] at hn
  simp only [lapRescale, ite_eq_right hn', lap, reciprocalDifference,
    Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem snappedInverse_tail (x : Family) (h : ∀ n : Grid, n.1.natAbs≤20 → toRealSeq x n=0) :
    snappedInverse x = snappedTail x := by
  rw [← (hasSum_single_mapCLM snappedInverse x).tsum_eq,
    ← (hasSum_single_mapCLM snappedTail x).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : n.1.natAbs≤20
  · rw [h _ hn, single_smul, zero_smul, map_zero, map_zero]
  · rw [single_smul, map_smul, map_smul, snappedInverse_atom_tail _ (lt_of_not_ge hn)]

theorem originalInverseColumn_coeff (j : ℕ) (n : Grid) :
    toRealSeq (inverseFiniteColumn j) n =
      if n ∈ modeBox then
        (((inverseCoefficient n.1.natAbs j n.2.1.natAbs n.2.2.natAbs /
          (if j=0 then 1 else 2) : ℚ) : ℝ) : ℂ) else 0 :=
  inverseFiniteColumn_coord j n

theorem originalInverse_atom (n : Grid) :
    regeneratedInverse (familyAtom n) =
      if n.1.natAbs ≤ 20 then inverseFiniteColumn n.1.natAbs * familyAtom (0,n.2)
      else lapRescale n.1 • familyAtom n := by
  split_ifs with h
  · exact inverse_atom_head n h
  · exact original_tail_atom n (lt_of_not_ge h)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
