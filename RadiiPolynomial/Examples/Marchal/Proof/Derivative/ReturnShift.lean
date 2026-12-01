import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParameterShift
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.StepDerivative
import RadiiPolynomial.Examples.Marchal.Proof.Center.SourceReturnSpec

/-! The actual archived head and corrected tail commute with parameter
mode translation on the ambient product. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

def shiftParameters (n : ℤ) : Parameters →L[ℂ] Parameters :=
  mulLeftCLM (single n (1:ℂ))

theorem shiftParameters_coeff (f : Parameters) (n k : ℤ) :
    toRealSeq (shiftParameters n f) k=toRealSeq f (k-n) := by
  rw [shiftParameters,mulLeftCLM_apply,mul_comm,toRealSeq_mul_single,mul_one]

def headShift (n : ℤ) (h : Head) : Head := WithLp.toLp 1 (fun i => shiftParameters n (h i))

def ambientShift (n : ℤ) : Ambient →L[ℂ] Ambient :=
  gatherRows (fun j => (parameterShift n).comp (rowProject j))

theorem ambientShift_coord (n : ℤ) (x : Ambient) (i : Fin 10) :
    ambientShift n x i=parameterShift n (x i) := by
  rw [ambientShift,gatherRows_apply]
  rfl

theorem ambientShift_inject (m : ℤ) (j : Fin 10) (f : Family) :
    ambientShift m (injectL j f)=injectL j (parameterShift m f) := by
  ext i
  rw [ambientShift_coord]
  by_cases h : i=j
  · subst i; simp
  · simp [injectL_apply,h]

theorem compressShift (n : ℤ) (x : Ambient) :
    compress (ambientShift n x)=headShift n (compress x) := by
  ext i
  change compress (ambientShift n x) i=shiftParameters n (compress x i)
  apply ext_toRealSeq
  funext p
  rw [compress_projection,compress_projection,shiftParameters_coeff,
    extractLane_coeff,extractLane_coeff,ambientShift_coord]
  simp only [parameterShift_coeff]

theorem timeInsertShift (m k : ℤ) (v : Parameters) :
    parameterShift m (timeInsert k v)=timeInsert k (shiftParameters m v) := by
  apply ext_toRealSeq
  funext p
  rw [parameterShift_coeff,timeInsert_coeff,timeInsert_coeff,shiftParameters_coeff]

theorem laneInsertShift (n : ℤ) (j : Fin 10) (k : ℤ) (f : Parameters) :
    parameterShift n (laneInsert j k f)=laneInsert j k (shiftParameters n f) := by
  unfold laneInsert
  split_ifs <;> simp [add_apply,smul_apply,map_add,map_smul,timeInsertShift]

theorem expandColShift (n : ℤ) (i : Fin activeRows) (f : Parameters) :
    ambientShift n (expandCol i f)=expandCol i (shiftParameters n f) := by
  unfold expandCol
  simp only [ContinuousLinearMap.comp_apply,smul_apply,map_smul,ambientShift_inject,laneInsertShift]

theorem expandShift (n : ℤ) (h : Head) :
    ambientShift n (expand h)=expand (headShift n h) := by
  unfold expand
  simp only [sum_apply,ContinuousLinearMap.comp_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact expandColShift n i (h i)

theorem matrixVectorShift (M : Matrix (Fin activeRows) (Fin activeRows) Parameters)
    (n : ℤ) (v : Head) :
    WithLp.toLp 1 (M.mulVec (headShift n v).ofLp) =
      headShift n (WithLp.toLp 1 (M.mulVec v.ofLp)) := by
  ext i
  change (∑ j, M i j * shiftParameters n (v j)) =
    shiftParameters n (∑ j, M i j*(v j))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change M i j*((single n (1:ℂ):Parameters)*v j) =
    (single n (1:ℂ):Parameters)*(M i j*v j)
  ring

theorem actualTailShift (n : ℤ) (x : Ambient) :
    actualTail (ambientShift n x)=ambientShift n (actualTail x) := by
  ext i
  rw [ambientShift_coord,actualTail_at,actualTail_at,ambientShift_coord]
  split_ifs with h
  · exact parameterShift_commute_diag tailSymbol _ tailSymbol_bound _ _
  · simp

theorem sourceReturnShift (n : ℤ) (x : Ambient) :
    sourceReturn (ambientShift n x)=ambientShift n (sourceReturn x) := by
  rw [sourceReturn_readback,sourceReturn_readback,compressShift,
    matrixVectorShift,actualTailShift,map_add,expandShift]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
