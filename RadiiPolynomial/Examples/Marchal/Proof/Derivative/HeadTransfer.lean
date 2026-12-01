import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadReadOperator
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactReturn

/-! Transfer between the compact and exact archived head returns. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

def compactHeadApply (h : Head) : Head := WithLp.toLp 1 (compactMatrix.mulVec h.ofLp)

theorem compress_compactReturn (h : Ambient) : compress (compactReturn h) = compactHeadApply (compress h) := by
  rw [compactReturn_readback,map_add,compress_expand,compress_actualTail,add_zero]
  rfl

theorem norm_compactHeadApply_le (h : Head) : ‖compactHeadApply h‖ ≤ 30*‖h‖ := by
  have readback : compactHeadApply h = compress (compactReturn (expand h)) := by
    rw [compress_compactReturn,compress_expand]
  rw [readback]
  calc
    _ ≤ ‖compactReturn (expand h)‖ := by
      simpa only [one_mul] using compress.le_of_opNorm_le norm_compress_le _
    _ ≤ 30*‖expand h‖ := compactReturn.le_of_opNorm_le norm_compactReturn_le _
    _ ≤ 30*‖h‖ := mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using expand.le_of_opNorm_le norm_expand_le h) (by norm_num)

theorem norm_compactHeadApply_sub_le (h k : Head) :
    ‖compactHeadApply h-compactHeadApply k‖ ≤ 30*‖h-k‖ := by
  have hm (v : Head) : compactHeadApply v = compress (compactReturn (expand v)) := by
    rw [compress_compactReturn,compress_expand]
  have hSub : compactHeadApply h-compactHeadApply k=compactHeadApply (h-k) := by
    simp only [hm,map_sub]
  rw [hSub]
  exact norm_compactHeadApply_le _

theorem norm_archivedHead_round_le (x : Ambient) :
    ‖archivedHeadApply (compress x)-compactHeadApply (compress x)‖ ≤ (5/10^9)*‖x‖ := by
  rw [←compress_sourceReturn,←compress_compactReturn,←map_sub,←sub_apply]
  calc
    _ ≤ ‖(sourceReturn-compactReturn) x‖ := by
      simpa only [one_mul] using compress.le_of_opNorm_le norm_compress_le
        ((sourceReturn-compactReturn) x)
    _ ≤ _ := (sourceReturn-compactReturn).le_of_opNorm_le norm_archive_sub_compact x

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
