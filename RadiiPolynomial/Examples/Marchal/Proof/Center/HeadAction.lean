import RadiiPolynomial.Examples.Marchal.Proof.Center.ParamDecode
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadAtRaw
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadReturn
import RadiiPolynomial.Examples.Marchal.Proof.Signed.SourceLayout

/-! Identify the actual normalized matrix output at the regenerated
centre with the checked signed Laurent row. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem headK_le : ∀ i : Fin activeRows, (headRow i).2.natAbs ≤ 70 := by native_decide

private theorem headSinePos : ∀ i : Fin activeRows,
    sineLane (headRow i).1 = true → 0 < (headRow i).2 := by native_decide

private theorem headMultiplier (j : Fin 10) (k : ℤ) :
    (if doubleLane j k then 2 else 1 : ℝ) =
      ((if j.val < 3 ∨ j = 9 ∨ k = 0 then 1 else 2 : ℕ):ℝ) := by
  have e : doubleLane j k = true ↔ ¬(j.val < 3 ∨ j=9 ∨ k=0) := by
    simp only [doubleLane,mirrored,Bool.and_eq_true,decide_eq_true_eq]
    omega
  by_cases h : doubleLane j k=true
  · simp [h,e.mp h]
  · have h' : j.val < 3 ∨ j=9 ∨ k=0 := by by_contra hn; exact h (e.mpr hn)
    simp [h,h']

theorem weightNum_eq (i : Fin activeRows) :
    (headWeightNum i.val:ℝ) = (headWeightDenom:ℝ)*realHeadWeight i := by
  have hk := headK_le i
  rcases er : headRow i with ⟨j,k⟩
  rw [er] at hk
  have er' : layout[i.val]! = (j,k) := er
  unfold headWeightNum realHeadWeight
  rw [er,er']
  dsimp only
  rw [headMultiplier]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change _ = (10:ℝ)^70*(_*((11/10:ℝ)^k.natAbs))
  have h : (10:ℝ)^70 = (10:ℝ)^k.natAbs * (10:ℝ)^(70-k.natAbs) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  rw [h,div_pow]
  field_simp

theorem weightRatio_eq (i j : Fin activeRows) :
    (weightRatio i j:ℝ) = realHeadWeight i / realHeadWeight j := by
  unfold weightRatio
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,weightNum_eq,weightNum_eq]
  have h : (headWeightDenom:ℝ) ≠ 0 := by unfold headWeightDenom; positivity
  field_simp [h,(realHeadWeight_pos j).ne']

def inverseExprAt (i j : Fin activeRows) : CExpr :=
  inverseExpr (sourceGroups[i.val/32]!).2.2 (i.val%32) j.val

theorem inverse_decodes (i j : Fin activeRows) :
    pDecoded (inverseExprAt i j) 20 scaleNat = roundParamEntry i j := by
  unfold inverseExprAt inverseExpr
  rw [pDecoded_table _ (by simp)]
  unfold roundParamEntry
  simp only [Array.size_ofFn]
  apply Finset.sum_congr rfl
  intro n hn
  have hN : ((n:ℤ)-20).natAbs ≤ 20 := by
    have h := Finset.mem_range.mp hn
    omega
  simp [Finset.mem_range.mp hn,roundMatCoeff,hN,gauss,
    div_eq_mul_inv,mul_comm]

private theorem imaginary_gauss (a b : ℤ) :
    gauss (-b) a = I*gauss a b := by
  simp only [gauss,Int.cast_neg]
  linear_combination -(b:ℂ)*Complex.I_sq

theorem input_decodes (i : Fin activeRows) :
    pDecoded headInputs[i.val]! 120 commonDenom = rawProjected i := by
  have he : headInputs[i.val]! = headRaw i.val := by simp [headInputs,i.isLt]
  rw [he]
  have hs := headSinePos i
  rcases hrow : headRow i with ⟨j,k⟩
  have er : layout[i.val]! = (j,k) := hrow
  unfold headRaw rawProjected
  rw [hrow,er]
  dsimp
  rw [pDecoded_table _ (by simp)]
  unfold paramSynth
  simp only [Array.size_ofFn]
  apply Finset.sum_congr rfl
  intro n hn
  have hN := Finset.mem_range.mp hn
  simp only [Array.getElem?_ofFn,dite_eq_left hN,Option.getD_some]
  by_cases hsin : sineLane j = true
  · have hh := hs (by simpa only [hrow] using hsin)
    have hk : 0 < k := by simpa only [hrow] using hh
    have hcond : j=4 ∨ j=6 ∨ j=8 := by simpa [sineLane] using hsin
    simp only [hcond,ite_true,analysisPhase,hsin,show ¬ k<0 by omega,ite_false]
    rw [imaginary_gauss]
    ring
  · have hcond : ¬(j=4 ∨ j=6 ∨ j=8) := by simpa [sineLane] using hsin
    simp [hcond,analysisPhase,hsin]

def roundedHeadOperator : Head →L[ℂ] Head :=
  RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols

set_option maxHeartbeats 1200000 in
theorem roundedHeadAtRaw (i : Fin activeRows) :
    roundedHeadOperator (compress rawAmbient) i =
      ((realHeadWeight i:ℝ):ℂ) •
        pDecoded (headFormula (sourceGroups[i.val/32]!).2.2 (i.val%32)) 140
          (scaleNat*commonDenom) := by
  change normalizedMatrix.mulVec (compress rawAmbient).ofLp i = _
  rw [Matrix.mulVec,dotProduct,pDecoded_head]
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp only [List.toFinset_finRange,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [normalizedMatrix, compress_raw j]
  change ((weightRatio i j:ℂ) • roundParamEntry i j)*
    (((realHeadWeight j:ℝ):ℂ) • rawProjected j) =
    ((realHeadWeight i:ℝ):ℂ) •
      (pDecoded (inverseExprAt i j) 20 scaleNat * pDecoded headInputs[j.val]! 120 commonDenom)
  rw [inverse_decodes,input_decodes,smul_mul_assoc,mul_smul_comm,smul_smul]
  have h : (weightRatio i j:ℂ)*((realHeadWeight j:ℝ):ℂ) = ((realHeadWeight i:ℝ):ℂ) := by
    rw [← Complex.ofReal_ratCast, weightRatio_eq]
    push_cast
    exact div_mul_cancel₀ _ (by exact_mod_cast (realHeadWeight_pos j).ne')
  rw [h]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
