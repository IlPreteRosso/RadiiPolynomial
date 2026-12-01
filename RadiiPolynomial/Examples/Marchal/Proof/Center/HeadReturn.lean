import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadLinear
import RadiiPolynomial.Examples.Marchal.Proof.Signed.MatrixBudget

/-! A bounded return using the actual regenerated matrix coefficients
and the corrected, reordered infinite Fourier tail. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped ENNReal BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section

def roundMatCoeff (i j : Fin activeRows) (n : ℤ) : ℤ×ℤ :=
  let (_,_,data) := sourceGroups[i.val/32]!
  if n.natAbs ≤ 20 then data[((i.val%32)*activeRows+j.val)*21+n.natAbs]!
  else (0,0)

def weightRatio (i j : Fin activeRows) : ℚ :=
  (headWeightNum i.val : ℚ)/(headWeightNum j.val : ℚ)

theorem weightRatio_nonneg (i j : Fin activeRows) : 0 ≤ weightRatio i j := by
  unfold weightRatio
  positivity

private def coordCost (a : ℤ×ℤ) : ℚ := (a.1.natAbs+a.2.natAbs : ℕ)

def roundEntryUpper (i j : Fin activeRows) : ℚ :=
  ∑ n ∈ Finset.range 41, coordCost (roundMatCoeff i j ((n:ℤ)-20))/(scaleNat:ℚ)

def roundColumnUpper (j : Fin activeRows) : ℚ :=
  ∑ i : Fin activeRows, weightRatio i j * roundEntryUpper i j

theorem roundColumnUpper_le : ∀ j : Fin activeRows, roundColumnUpper j ≤ 29 := by
  native_decide

def roundParamEntry (i j : Fin activeRows) : Parameters :=
  ∑ n ∈ Finset.range 41,
    let a := roundMatCoeff i j ((n:ℤ)-20)
    single ((n:ℤ)-20) (((a.1:ℂ)+I*(a.2:ℂ))/(scaleNat:ℂ))

theorem norm_roundParamEntry_le (i j : Fin activeRows) :
    ‖roundParamEntry i j‖ ≤ (roundEntryUpper i j:ℝ) := by
  unfold roundParamEntry roundEntryUpper
  rw [Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  let a := roundMatCoeff i j ((n:ℤ)-20)
  change ‖(single ((n:ℤ)-20) (((a.1:ℂ)+I*(a.2:ℂ))/(scaleNat:ℂ)) : Parameters)‖ ≤ _
  rw [norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖((a.1:ℂ)+I*(a.2:ℂ))/(scaleNat:ℂ)‖ * 1 ≤ _
  rw [mul_one,norm_div]
  rw [show ‖(scaleNat:ℂ)‖ = (scaleNat:ℝ) by simp]
  rw [Rat.cast_div,Rat.cast_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ‖(a.1:ℂ)+I*(a.2:ℂ)‖ ≤ (↑(a.1.natAbs+a.2.natAbs):ℝ)
  rw [Nat.cast_add]
  have h (z : ℤ) : ‖(z:ℂ)‖ = (z.natAbs:ℝ) := by
    rw [Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,h,h]

def normalizedMatrix : Matrix (Fin activeRows) (Fin activeRows) Parameters :=
  fun i j => (weightRatio i j:ℂ) • roundParamEntry i j

theorem normalizedMatrix_cols (j : Fin activeRows) :
    ∑ i, ‖normalizedMatrix i j‖ ≤ 29 := by
  have h : (roundColumnUpper j:ℝ) ≤ 29 := by exact_mod_cast roundColumnUpper_le j
  refine le_trans ?_ h
  unfold roundColumnUpper
  rw [Rat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold normalizedMatrix
  rw [norm_smul,← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by exact_mod_cast weightRatio_nonneg i j), Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (norm_roundParamEntry_le i j) (by exact_mod_cast weightRatio_nonneg i j)

def roundedHead : Ambient →L[ℂ] Ambient :=
  expand.comp ((RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols).comp compress)

theorem norm_roundedHead_le : ‖roundedHead‖ ≤ 29 := by
  unfold roundedHead
  calc
    _ ≤ ‖expand‖ * ‖(RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols).comp compress‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (29*1) := by
      apply mul_le_mul norm_expand_le _ (norm_nonneg _) zero_le_one
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.norm_headMulVec_le _ _ (by norm_num) _) norm_compress_le
          (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

def tailSwap : Equiv.Perm (Fin 10) :=
  (Equiv.swap 3 6).trans ((Equiv.swap 4 7).trans (Equiv.swap 5 8))

def tailPart (i : Fin 10) : Ambient →L[ℂ] Ambient :=
  if 3 ≤ i.val then
    (injectL i).comp (tailDiag.comp
      (PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) (tailSwap i)))
  else 0

def actualTail : Ambient →L[ℂ] Ambient := ∑ i, tailPart i

theorem tailPart_apply_le (i : Fin 10) (x : Ambient) :
    ‖tailPart i x‖ ≤ (1/71:ℝ)*‖x (tailSwap i)‖ := by
  unfold tailPart
  split
  · simp only [ContinuousLinearMap.comp_apply, injectL_norm]
    exact tailDiag.le_of_opNorm_le tailDiag_norm _
  · simp

theorem norm_actualTail_le : ‖actualTail‖ ≤ 1/71 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  unfold actualTail
  rw [sum_apply, sumNorm x]
  calc
    _ ≤ ∑ i : Fin 10, ‖tailPart i x‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 10, (1/71:ℝ)*‖x (tailSwap i)‖ :=
      Finset.sum_le_sum (fun i _ => tailPart_apply_le i x)
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun r : ℝ => (1/71:ℝ)*r)
        (Equiv.sum_comp tailSwap (fun j => ‖x j‖))

def roundedReturn : Ambient →L[ℂ] Ambient := roundedHead + actualTail

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
