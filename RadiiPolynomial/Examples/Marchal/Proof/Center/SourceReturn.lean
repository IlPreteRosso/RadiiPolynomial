import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadReturn

/-! Use the exact dyadic inverse in both bounded returns on the marked coefficient space. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096

def roundQ (q : ℚ) : ℤ := ⌊q*(scale:ℚ)+1/2⌋
def roundPair (p : ℚ×ℚ) : ℤ×ℤ := (roundQ p.1,roundQ p.2)

private theorem roundPair_zero : roundPair (0,0) = (0,0) := by
  norm_num [roundPair,roundQ]

def gridRat (p : ℤ×ℤ) : ℚ×ℚ :=
  ((p.1:ℚ)/(scale:ℚ),(p.2:ℚ)/(scale:ℚ))

private theorem roundQ_grid (a : ℤ) : roundQ ((a:ℚ)/(scale:ℚ)) = a := by
  have h : (scale:ℚ) ≠ 0 := by norm_num [scale]
  unfold roundQ
  rw [div_mul_cancel₀ _ h, Int.floor_intCast_add]
  norm_num

theorem roundPair_gridRat (p : ℤ×ℤ) : roundPair (gridRat p) = p := by
  rcases p with ⟨a,b⟩
  simp only [roundPair,gridRat,roundQ_grid]

def exactGroups : Array (Array (ℚ×ℚ)) :=
  sourceGroups.map (fun g => g.2.2.map gridRat)

theorem exactGroups_round (g : Fin 9) :
    (exactGroups[g.val]!).map roundPair = (sourceGroups[g.val]!).2.2 := by
  have hg : g.val < sourceGroups.size := g.isLt
  have he : g.val < exactGroups.size := by simpa only [exactGroups,Array.size_map] using hg
  rw [getElem!_pos exactGroups g.val he, getElem!_pos sourceGroups g.val hg]
  simp only [exactGroups,Array.getElem_map,Array.map_map]
  have f : roundPair ∘ gridRat = id := funext roundPair_gridRat
  rw [f,Array.map_id]

private theorem round_get (a : Array (ℚ×ℚ)) (k : ℕ) :
    (a.map roundPair)[k]! = roundPair a[k]! := by
  by_cases h : k < a.size
  · simp [h]
  · simp [h]
    change (0,0) = roundPair (0,0)
    exact roundPair_zero.symm

def exactMatCoeff (i j : Fin activeRows) (n : ℤ) : ℚ×ℚ :=
  if n.natAbs ≤ 20 then
    (exactGroups[i.val/32]!)[((i.val%32)*activeRows+j.val)*21+n.natAbs]!
  else (0,0)

theorem matrix_rounds (i j : Fin activeRows) (n : ℤ) :
    roundPair (exactMatCoeff i j n) = roundMatCoeff i j n := by
  unfold exactMatCoeff roundMatCoeff
  dsimp
  by_cases h : n.natAbs ≤ 20
  · simp only [ite_eq_left h]
    have hi : i.val / 32 < 9 := by
      have hh := i.isLt
      change i.val < 286 at hh
      omega
    have hg := exactGroups_round ⟨i.val/32, hi⟩
    rw [← round_get, hg]
  · simp [h,roundPair_zero]

def exactParamEntry (i j : Fin activeRows) : Parameters :=
  ∑ n ∈ Finset.range 41,
    let a := exactMatCoeff i j ((n:ℤ)-20)
    single ((n:ℤ)-20) ((a.1:ℂ)+I*(a.2:ℂ))

def parameterError (i j : Fin activeRows) : Parameters :=
  exactParamEntry i j-roundParamEntry i j

private theorem entry_error (i j : Fin activeRows) (n : ℤ) :
    let a := exactMatCoeff i j n
    let b := roundMatCoeff i j n
    ‖((a.1:ℂ)+I*(a.2:ℂ)) - (((b.1:ℂ)+I*(b.2:ℂ))/(scaleNat:ℂ))‖ ≤ 1/(scaleNat:ℝ) := by
  dsimp
  rw [← matrix_rounds]
  let a := exactMatCoeff i j n
  change ‖((a.1:ℂ)+I*(a.2:ℂ)) - (((roundQ a.1:ℂ)+I*(roundQ a.2:ℂ))/(scaleNat:ℂ))‖ ≤ _
  have hs : (scaleNat:ℂ) = (scale:ℂ) := by norm_num [scaleNat,scale]
  have hsR : (scaleNat:ℝ) = (scale:ℝ) := by norm_num [scaleNat,scale]
  rw [hs,hsR]
  rw [show (a.1:ℂ)+I*(a.2:ℂ) - (((roundQ a.1:ℂ)+I*(roundQ a.2:ℂ))/(scale:ℂ)) =
      (((a.1:ℚ)-(roundQ a.1:ℚ)/(scale:ℚ)):ℂ) +
        I*(((a.2:ℚ)-(roundQ a.2:ℚ)/(scale:ℚ)):ℂ) by push_cast; ring]
  let r : ℚ := a.1-(roundQ a.1:ℚ)/(scale:ℚ)
  let s : ℚ := a.2-(roundQ a.2:ℚ)/(scale:ℚ)
  have hq₁ : |r| ≤ 1/(2*(scale:ℚ)) := by simpa [r,roundQ] using oneEntryRoundBudget a.1
  have hq₂ : |s| ≤ 1/(2*(scale:ℚ)) := by simpa [s,roundQ] using oneEntryRoundBudget a.2
  have h₁ : |(r:ℝ)| ≤ 1/(2*(scale:ℝ)) := by exact_mod_cast hq₁
  have h₂ : |(s:ℝ)| ≤ 1/(2*(scale:ℝ)) := by exact_mod_cast hq₂
  have h : ‖(r:ℂ)+I*(s:ℂ)‖ ≤ 1/(scale:ℝ) := calc
    _ ≤ ‖(r:ℂ)‖+‖I*(s:ℂ)‖ := norm_add_le _ _
    _ = |(r:ℝ)| + |(s:ℝ)| := by rw [norm_mul,Complex.norm_I,one_mul,
      Complex.norm_ratCast,Complex.norm_ratCast]
    _ ≤ 1/(2*(scale:ℝ))+1/(2*(scale:ℝ)) := add_le_add h₁ h₂
    _ = _ := by norm_num [scale]
  simpa [r,s] using h

private theorem single_sub_coeff (n : ℤ) (c d : ℂ) :
    (single n c : Parameters)-single n d = single n (c-d) := by
  rw [single_smul n c,single_smul n d,single_smul n (c-d),sub_smul]

theorem norm_parameterError_le (i j : Fin activeRows) :
    ‖parameterError i j‖ ≤ 41/(scaleNat:ℝ) := by
  unfold parameterError exactParamEntry roundParamEntry
  rw [← Finset.sum_sub_distrib]
  have hsum : (∑ n ∈ Finset.range 41, 1/(scaleNat:ℝ)) = 41/(scaleNat:ℝ) := by
    simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [← hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [single_sub_coeff,norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖_‖ * 1 ≤ _
  rw [mul_one]
  exact entry_error i j ((n:ℤ)-20)

theorem weightRatio_le (i j : Fin activeRows) : weightRatio i j ≤ 1600 := by
  have hl := (sourceHeadWeights j).1
  have hu := (sourceHeadWeights i).2
  have hpos : (0:ℚ) < (headWeightNum j.val:ℚ) := by exact_mod_cast ((by positivity : 0 < headWeightDenom).trans_le hl)
  unfold weightRatio
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast hu.trans (Nat.mul_le_mul_left 1600 hl)

def normalizedError : Matrix (Fin activeRows) (Fin activeRows) Parameters :=
  fun i j => (weightRatio i j:ℂ) • parameterError i j

theorem normalizedError_cols (j : Fin activeRows) :
    ∑ i, ‖normalizedError i j‖ ≤ 2/10^17 := by
  have hround : (286*41*1600:ℝ)/(scaleNat:ℝ) ≤ 2/10^17 := by
    norm_num [scaleNat]
  refine le_trans ?_ hround
  have hsum : (∑ i : Fin activeRows, 1600*(41/(scaleNat:ℝ))) = (286*41*1600:ℝ)/(scaleNat:ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ (weightRatio i j:ℝ) := by exact_mod_cast weightRatio_nonneg i j
  have h : (weightRatio i j:ℝ) ≤ 1600 := by exact_mod_cast weightRatio_le i j
  unfold normalizedError
  rw [norm_smul,← Complex.ofReal_ratCast, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact mul_le_mul h (norm_parameterError_le i j) (norm_nonneg _) (by norm_num)

def returnCorrection : Ambient →L[ℂ] Ambient :=
  expand.comp ((RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedError (2/10^17) normalizedError_cols).comp compress)

theorem norm_returnCorrection_le : ‖returnCorrection‖ ≤ 2/10^17 := by
  unfold returnCorrection
  calc
    _ ≤ ‖expand‖ * ‖(RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedError (2/10^17) normalizedError_cols).comp compress‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ((2/10^17)*1) := by
      apply mul_le_mul norm_expand_le _ (norm_nonneg _) zero_le_one
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.norm_headMulVec_le _ _ (by norm_num) _) norm_compress_le
          (norm_nonneg _) (by norm_num))
    _ = _ := by ring

def sourceReturn : Ambient →L[ℂ] Ambient := roundedReturn + returnCorrection

theorem norm_sourceReturn_sub_le : ‖sourceReturn-roundedReturn‖ ≤ 2/10^17 := by
  unfold sourceReturn
  rw [add_sub_cancel_left]
  exact norm_returnCorrection_le

theorem norm_sourceReturn_le : ‖sourceReturn‖ ≤ 30 := by
  unfold sourceReturn roundedReturn
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add norm_roundedHead_le norm_actualTail_le)) norm_returnCorrection_le).trans (by norm_num))

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
