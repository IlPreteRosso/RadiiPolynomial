import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactParameter

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

def compactCorrection : Ambient →L[ℂ] Ambient :=
  expand.comp ((RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec correctionMatrix inverseError
    correctionMatrix_cols).comp compress)

theorem norm_compactCorrection_le : ‖compactCorrection‖ ≤ inverseError := by
  unfold compactCorrection
  calc
    _ ≤ ‖expand‖ * ‖(RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec correctionMatrix inverseError
        correctionMatrix_cols).comp compress‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*(inverseError*1) := by
      apply mul_le_mul norm_expand_le _ (norm_nonneg _) zero_le_one
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.norm_headMulVec_le _ _ (by norm_num) _) norm_compress_le
          (norm_nonneg _) (by norm_num))
    _ = _ := by ring

def compactReturn : Ambient →L[ℂ] Ambient := roundedReturn+compactCorrection

theorem norm_compactReturn_le : ‖compactReturn‖≤30 := by
  unfold compactReturn roundedReturn
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add norm_roundedHead_le norm_actualTail_le))
    norm_compactCorrection_le).trans (by norm_num [inverseError]))

theorem norm_archive_sub_compact : ‖sourceReturn-compactReturn‖≤5/10^9 := by
  have h : sourceReturn-compactReturn =
      (sourceReturn-roundedReturn)-compactCorrection := by unfold compactReturn; abel
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add norm_sourceReturn_sub_le norm_compactCorrection_le).trans
    (by norm_num [inverseError]))

def compactMatrix : Matrix (Fin activeRows) (Fin activeRows) Parameters :=
  fun i j => (weightRatio i j:ℂ) • compactParam i j

theorem compactMatrix_add : compactMatrix=normalizedMatrix+correctionMatrix := by
  funext i j
  change (weightRatio i j:ℂ) • compactParam i j =
    (weightRatio i j:ℂ) • roundParamEntry i j +
      (weightRatio i j:ℂ) • (compactParam i j-roundParamEntry i j)
  rw [smul_sub,add_sub_cancel]

theorem compactReturn_readback (x : Ambient) :
    compactReturn x =
      expand (WithLp.toLp 1 (compactMatrix.mulVec (compress x).ofLp))+actualTail x := by
  have h :
      RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols (compress x) +
      RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec correctionMatrix inverseError correctionMatrix_cols (compress x) =
        WithLp.toLp 1 (compactMatrix.mulVec (compress x).ofLp) := by
    ext i
    change normalizedMatrix.mulVec (compress x).ofLp i +
      correctionMatrix.mulVec (compress x).ofLp i =
        compactMatrix.mulVec (compress x).ofLp i
    simp only [compactMatrix_add,Matrix.add_mulVec,Pi.add_apply]
  change (expand (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols (compress x)) +
      actualTail x) + expand (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec correctionMatrix inverseError
        correctionMatrix_cols (compress x)) = _
  rw [←h,map_add]
  abel

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
