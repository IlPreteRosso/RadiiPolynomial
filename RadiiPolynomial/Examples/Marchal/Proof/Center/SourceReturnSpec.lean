import RadiiPolynomial.Examples.Marchal.Proof.Center.TailReturnSymmetry

/-! Pointwise readback of the rounded-plus-correction implementation
as the exact archived matrix action. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096

def archivedMatrix : Matrix (Fin activeRows) (Fin activeRows) Parameters :=
  fun i j => (weightRatio i j:ℂ) • exactParamEntry i j

theorem archivedMatrix_add :
    archivedMatrix = normalizedMatrix+normalizedError := by
  ext i j
  change (weightRatio i j:ℂ) • exactParamEntry i j =
    (weightRatio i j:ℂ) • roundParamEntry i j+
      (weightRatio i j:ℂ) • (exactParamEntry i j-roundParamEntry i j)
  rw [smul_sub,add_sub_cancel]

theorem sourceReturn_readback (x : Ambient) :
    sourceReturn x = expand (WithLp.toLp 1 (archivedMatrix.mulVec (compress x).ofLp))+
      actualTail x := by
  have h :
    RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols (compress x)+
      RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedError (2/10^17) normalizedError_cols (compress x) =
        WithLp.toLp 1 (archivedMatrix.mulVec (compress x).ofLp) := by
    ext i
    change normalizedMatrix.mulVec (compress x).ofLp i + normalizedError.mulVec (compress x).ofLp i =
      archivedMatrix.mulVec (compress x).ofLp i
    simp only [archivedMatrix_add,Matrix.add_mulVec,Pi.add_apply]
  change (expand (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedMatrix 29 normalizedMatrix_cols (compress x))+
      actualTail x)+
      expand (RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix.headMulVec normalizedError (2/10^17) normalizedError_cols (compress x)) = _
  rw [←h,map_add]
  abel

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
