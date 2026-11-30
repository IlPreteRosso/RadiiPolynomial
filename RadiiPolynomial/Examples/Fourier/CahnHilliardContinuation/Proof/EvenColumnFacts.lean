import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.DerivativeResponse
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SignedCoarseGate
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.InverseWitness
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.FiniteDefectAdapter

/-! Exact norm data for the inverse columns and the finite linear
diagonal defect in the snapped equation. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

set_option maxRecDepth 4096

theorem evenSpatialAtom_coeff (j : ℕ) (k n m : ℤ) :
    toRealSeq (evenSpatialAtom j) (k,n,m) =
      if k.natAbs=j ∧ n=0 ∧ m=0 then 1 else 0 := by
  have hv (k n m : ℤ) : toRealSeq (1:Family) (k,n,m) =
      if k=0 then (if n=0∧m=0 then 1 else 0) else 0 := by
    rw [one_eq_single_zero,toRealSeq_single]
    by_cases hk:k=0
    · subst k; simp
    · rw [ite_eq_right hk,ite_eq_right (fun h => hk (congrArg (fun p:Grid=>p.1) h))]
  have h := spatialRow_coeff j 1 _ hv k n m
  rw [mul_one] at h
  rw [h]
  split_ifs <;> simp_all

theorem multiplicity_real (j : ℕ) : (spatialMultiplicity j : ℝ)=columnWeight j := by
  unfold spatialMultiplicity columnWeight
  split_ifs <;> norm_num

theorem snappedInverse_cosine_head_data (j : ℕ) (hj : j≤20) :
    snappedInverse (evenSpatialAtom j) =
      ofRationalTable modeBox (fun n => (signedInverseNumerator j n:ℚ)/scale) := by
  rw [snappedInverse_evenRows j hj]
  apply ext_toRealSeq
  funext z
  rcases z with ⟨k,n,m⟩
  rw [toRealSeq_smul, Pi.smul_apply,
    assembleRows_coeff 20 (fun i=>inverseParamRow i j) _ (fun i a b c=>inverseParamRow_flattened i j a b c),
    ofRationalTable_coeff]
  have hBox : (k,n,m) ∈ modeBox ↔ k.natAbs≤20 ∧ n.natAbs≤24 ∧ m.natAbs≤24 := by
    have hi (a : ℤ) (r : ℕ) : a ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) ↔ a.natAbs≤r := by
      rw [Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs]
      exact_mod_cast (Iff.rfl : a.natAbs≤r ↔ a.natAbs≤r)
    simp only [modeBox,Finset.mem_product]
    exact and_congr (hi k 20) (and_congr (hi n 24) (hi m 24))
  simp only [hBox, signedInverseNumerator]
  by_cases hk:k.natAbs≤20
  · rw [ite_eq_left hk]
    by_cases hn : n.natAbs≤24 ∧ m.natAbs≤24
    · simp only [hk,hn.1,hn.2,and_self,ite_true,smul_eq_mul,Rat.cast_div,Rat.cast_intCast,
        Complex.ofReal_div,Complex.ofReal_intCast]
      ring
    · have hz : snap 0=0 := by
        unfold snap
        rw [zero_mul,zero_add]
        apply Int.floor_eq_iff.mpr
        norm_num
      have hh : ¬(k.natAbs≤20 ∧ j≤20 ∧ n.natAbs≤24 ∧ m.natAbs≤24) := by omega
      rw [inverseInt,inverseCoefficient,ite_eq_right hh,hz,Int.cast_zero,smul_zero]
      simp [hk,hn]
  · simp [hk]

private theorem signedAAt_head (j : ℕ) (hj : j≤20) :
    signedAAt j = signedInverseMass j := by
  have hsize : j<signedLowInverseMasses.size := by simp [signedLowInverseMasses]; omega
  rw [signedAAt,ite_eq_left hj]
  rw [getElem!_pos signedLowInverseMasses j hsize]
  let f : Fin 21 → ℚ := fun d => signedInverseMass d.val
  have h' : j<(Array.ofFn f).size := by simp only [Array.size_ofFn]; omega
  have he := Array.getElem_ofFn (f := f) h'
  exact he

private theorem positive_mult (j : ℕ) : 0 < (spatialMultiplicity j : ℝ) := by
  unfold spatialMultiplicity
  split_ifs <;> norm_num

theorem snappedInverse_even_head_bound (j : ℕ) (hj : j≤20) :
    ‖snappedInverse (evenSpatialAtom j)‖ ≤ (spatialMultiplicity j:ℝ)*(signedAAt j:ℝ) := by
  rw [snappedInverse_cosine_head_data j hj,
    fixedDiv_norm modeBox _ (by norm_num [scale]),signedAAt_head j hj,signedInverseMass,ite_eq_left hj]
  push_cast
  have hS : (scale:ℝ)≠0 := by norm_num [scale]
  have hM := (positive_mult j).ne'
  field_simp
  exact le_rfl

private theorem tail_lowEigen (j : ℕ) (hj : 20<j) :
    snappedInverse (evenSpatialAtom j) = (((-(piSquareQ*(j:ℝ)^2))⁻¹ : ℝ):ℂ) • evenSpatialAtom j := by
  have h0 : j≠0 := by omega
  have hp : 20<(((j:ℤ),0,0):Grid).1.natAbs := by simpa using hj
  have hn : 20<((-(j:ℤ),0,0):Grid).1.natAbs := by simpa using hj
  rw [evenSpatialAtom,ite_eq_right h0,map_add,snappedInverse_atom_tail _ hp,snappedInverse_atom_tail _ hn]
  simp only [snappedTail,diagCLM_single,mul_one,snappedTailSymbol,Int.natAbs_neg,Int.natAbs_natCast,ite_eq_left hj,
    Int.cast_neg,Int.cast_natCast,neg_sq,smul_add]
  rw [single_smul ((j:ℤ),0,0),single_smul (-(j:ℤ),0,0)]

theorem snappedInverse_even_bound (j : ℕ) :
    ‖snappedInverse (evenSpatialAtom j)‖ ≤ (spatialMultiplicity j:ℝ)*(signedAAt j:ℝ) := by
  by_cases h : j≤20
  · exact snappedInverse_even_head_bound j h
  · have hj : 20<j := lt_of_not_ge h
    rw [tail_lowEigen _ hj,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_neg,
      abs_of_nonneg (mul_nonneg (zero_le_one.trans piSquareQ_ge_one) (sq_nonneg _))]
    have hA : ((piSquareQ*(j:ℝ)^2)⁻¹:ℝ) = (signedAAt j:ℝ) := by
      rw [signedAAt,ite_eq_right h,piSquareQ]
      push_cast
      have hS : (scale:ℝ)≠0 := by norm_num [scale]
      field_simp
    rw [hA,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by rw [←hA]; exact inv_nonneg.mpr (mul_nonneg (zero_le_one.trans piSquareQ_ge_one) (sq_nonneg _)))
    rw [multiplicity_real]
    unfold evenSpatialAtom columnWeight
    have hj' : j≠0 := by omega
    rw [ite_eq_right hj',ite_eq_right hj']
    simpa only [norm_familyAtom,one_add_one_eq_two] using
      norm_add_le (familyAtom ((j:ℤ),0,0)) (familyAtom (-(j:ℤ),0,0))

theorem boundedLap_even_head (j : ℕ) (hj : j≤20) :
    boundedLaplacian piSquareQ (evenSpatialAtom j) = (-(piSquareQ:ℂ)*(j:ℂ)^2) • evenSpatialAtom j := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [lapCosineCol j hj,toRealSeq_smul,Pi.smul_apply,evenSpatialAtom_coeff]
  split_ifs <;> simp [smul_eq_mul]

def snappedDiagDefect (j : ℕ) : Family :=
  if j≤20 then evenSpatialAtom j - snappedInverse (boundedLaplacian piSquareQ (evenSpatialAtom j)) else 0

theorem snappedDiagDefect_data (j : ℕ) (hj : j≤20) :
    snappedDiagDefect j =
      ofRationalTable modeBox (fun n => (signedDiagNumerator j n:ℚ)/((scale^2:ℤ):ℚ)) := by
  rw [snappedDiagDefect,ite_eq_left hj,boundedLap_even_head j hj,map_smul,snappedInverse_cosine_head_data _ hj]
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [toRealSeq_sub,Pi.sub_apply,evenSpatialAtom_coeff,toRealSeq_smul,Pi.smul_apply,
    ofRationalTable_coeff,ofRationalTable_coeff]
  simp only [signedDiagNumerator]
  by_cases hp : (k,n,m) ∈ modeBox
  · rw [ite_eq_left hp,ite_eq_left hp]
    have h0 : (scale:ℂ)≠0 := by norm_num [scale]
    by_cases hk : k.natAbs=j ∧ n=0 ∧ m=0
    · simp only [ite_eq_left hk,smul_eq_mul,piSquareQ]
      push_cast
      field_simp [h0]
      ring
    · simp only [ite_eq_right hk,smul_eq_mul,piSquareQ,zero_add]
      push_cast
      field_simp [h0]
      ring
  · rw [ite_eq_right hp,ite_eq_right hp,smul_zero,sub_zero]
    have hk : ¬(k.natAbs=j ∧ n=0 ∧ m=0) := by
      intro hk
      have hNat : (k.natAbs:ℤ)=|k| := Int.natCast_natAbs _
      have hlow : |k|≤20 := by omega
      apply hp
      simp [modeBox,Finset.mem_product,Finset.mem_Icc,(abs_le.mp hlow).1,(abs_le.mp hlow).2,hk.2.1,hk.2.2]
    rw [ite_eq_right hk]

theorem snappedDiagDefect_bound (j : ℕ) :
    ‖snappedDiagDefect j‖ ≤ (spatialMultiplicity j:ℝ)*(signedDiagMass j:ℝ) := by
  by_cases h : j≤20
  · rw [snappedDiagDefect_data j h,fixedDiv_norm modeBox _ (by norm_num [scale]),signedDiagMass,ite_eq_left h]
    push_cast
    have hS : (scale:ℝ)≠0 := by norm_num [scale]
    have hM := (positive_mult j).ne'
    field_simp
    exact le_rfl
  · simp [snappedDiagDefect,signedDiagMass,h]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
