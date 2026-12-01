import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FoldedData

/-! Equality of the bounded snapped inverse applied to the raw residual
and the reconstructed signed head and diagonal tail witnesses. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg Finset BigOperators

private theorem intIcc_abs (a : ℤ) (m : ℕ) :
    a ∈ Finset.Icc (-(m:ℤ)) (m:ℤ) ↔ a.natAbs ≤ m := by
  rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
  exact_mod_cast (Iff.rfl : a.natAbs ≤ m ↔ a.natAbs ≤ m)

private theorem support_modeBox (k n m : ℤ) :
    (k,n,m) ∈ modeBox ↔ k.natAbs ≤ 20 ∧ n.natAbs ≤ 24 ∧ m.natAbs ≤ 24 := by
  simp only [modeBox,Finset.mem_product]
  exact and_congr (intIcc_abs k 20) (and_congr (intIcc_abs n 24) (intIcc_abs m 24))

private def multiplicity (j : ℕ) : ℂ := if j=0 then 1 else 2

set_option maxRecDepth 2048 in
private theorem snappedColumn_assemble (j : ℕ) :
    snappedColumn j = ((scale:ℂ)*multiplicity j)⁻¹ •
      assembleRows 20 (fun i => inverseParamRow i j) := by
  apply ext_toRealSeq
  funext r
  rcases r with ⟨k,n,m⟩
  simp only [snappedColumn, ofRationalTable_coeff, support_modeBox, snappedAt,
    toRealSeq_smul, Pi.smul_apply,
    assembleRows_coeff _ _ _ (fun i a b c => inverseParamRow_flattened i j a b c)]
  by_cases hk : k.natAbs ≤ 20
  · rw [ite_eq_left hk]
    by_cases hnm : n.natAbs ≤ 24 ∧ m.natAbs ≤ 24
    · simp only [hnm.1, hnm.2, hk, and_self, ite_true, Rat.cast_div, Rat.cast_intCast,
        Complex.ofReal_div, Complex.ofReal_intCast, smul_eq_mul]
      by_cases hj : j=0
      · simp [multiplicity,hj,div_eq_mul_inv,mul_comm]
      · simp [multiplicity,hj,div_eq_mul_inv,mul_comm,mul_assoc]
        ring
    · have he : ¬(k.natAbs ≤ 20 ∧ j ≤ 20 ∧ n.natAbs ≤ 24 ∧ m.natAbs ≤24) := by omega
      have hz : snap 0 = 0 := by
        unfold snap
        rw [zero_mul,zero_add]
        apply Int.floor_eq_iff.mpr
        norm_num
      simp [hk,hnm,inverseInt,inverseCoefficient,hz]
  · simp [hk]

set_option maxRecDepth 2048 in
private theorem snappedInverse_even_atom (j : ℕ) (hj : j≤20) :
    snappedInverse (evenSpatialAtom j) = (scale:ℂ)⁻¹ •
      assembleRows 20 (fun i => inverseParamRow i j) := by
  have hunit : familyAtom (0:Grid) = (1:Family) := one_eq_single_zero.symm
  by_cases hz : j=0
  · subst j
    rw [evenSpatialAtom, ite_eq_left rfl, ← hunit, snappedInverse_atom_head _ (by decide)]
    change snappedColumn 0 * familyAtom (0:Grid) = _
    rw [hunit,mul_one,snappedColumn_assemble,multiplicity,ite_eq_left rfl,mul_one]
  · have hp : (((j:ℤ),0,0):Grid).1.natAbs ≤ 20 := by simpa using hj
    have hn : ((-(j:ℤ),0,0):Grid).1.natAbs ≤ 20 := by simpa using hj
    rw [evenSpatialAtom, ite_eq_right hz, map_add, snappedInverse_atom_head _ hp,
      snappedInverse_atom_head _ hn]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hf : (familyAtom (0,0,0) : Family) = 1 := one_eq_single_zero.symm
    rw [hf,mul_one,snappedColumn_assemble,multiplicity,ite_eq_right hz, ← add_smul]
    congr 1
    have hS : (scale:ℂ) ≠ 0 := by norm_num [scale]
    field_simp
    norm_num

theorem snappedInverse_evenRows (j : ℕ) (hj : j≤20) :
    snappedInverse (evenSpatialAtom j) = (scale:ℂ)⁻¹ •
      assembleRows 20 (fun i => inverseParamRow i j) :=
  snappedInverse_even_atom j hj

private theorem spatial_zero_of_rect (a : Poly3) (h : Rect a (0,148,148))
    (p : Index) (hp : p ∈ a.coeff.support) : p.1 = 0 :=
  Nat.eq_zero_of_le_zero (h p hp).1

attribute [local irreducible] headRaw3

set_option maxRecDepth 4096 in
private theorem rawParam_poly_spatial_zero (j : ℕ) (p : Index)
    (hp : p ∈ (headRaw3 j).coeff.support) : p.1 = 0 :=
  spatial_zero_of_rect (headRaw3 j) (raw_rect j) p hp

set_option maxRecDepth 2048 in
private theorem snappedInverse_assemble :
    snappedInverse (assembleRows 20 rawParamRow) =
      (scale:ℂ)⁻¹ • assembleRows 20 headPolynomialRow := by
  unfold assembleRows
  rw [map_sum]
  calc
    _ = ∑ j ∈ Finset.range 21,
      (((scale:ℂ)⁻¹ • assembleRows 20 (fun i => inverseParamRow i j)) * rawParamRow j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j≤20 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
        change snappedInverse (evenSpatialAtom j * realizedShift (0,74,74) (headRaw3 j)) = _
        rw [snappedInverse_mul_param_poly _ _ _ rfl (rawParam_poly_spatial_zero j),
          snappedInverse_even_atom j hj']
        rfl
    _ = (scale:ℂ)⁻¹ • ∑ j ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
        evenSpatialAtom i * (inverseParamRow i j * rawParamRow j) := by
        simp only [assembleRows,smul_mul_assoc,Finset.sum_mul,mul_assoc,Finset.smul_sum]
    _ = (scale:ℂ)⁻¹ • ∑ i ∈ Finset.range 21, evenSpatialAtom i * headPolynomialRow i := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum]
        have hi' : i<21 := Finset.mem_range.mp hi
        rw [realized_head_row ⟨i,hi'⟩]
        rfl

theorem snappedInverse_rawWitness_identity :
    snappedInverse allRawWitness = headWitness + snappedTail rawTailWitness := by
  rw [rawWitness_folded,map_add,map_smul,snappedInverse_assemble,smul_smul,
    snappedInverse_tail rawTailWitness rawTail_zeroHead,headWitness_folded]
  simp only [Int.cast_mul, mul_inv_rev, mul_comm]

theorem snappedInverse_rawWitness_bound :
    ‖snappedInverse allRawWitness‖ ≤ 0.000011105 := by
  rw [snappedInverse_rawWitness_identity]
  exact referenceWitness_bound snappedTail snappedTail_norm

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
