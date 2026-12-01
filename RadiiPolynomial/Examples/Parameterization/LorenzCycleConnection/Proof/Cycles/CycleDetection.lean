import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleDefectNorm

import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.FiniteBlock

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness RadiiPolynomial
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim

private theorem detector_from_product {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] (A J : H →L[ℂ] H) (hd : ‖ContinuousLinearMap.id ℂ H-A.comp J‖ < 1) :
    Function.Injective A := by
  intro x y hxy
  apply sub_eq_zero.mp
  exact WeightedLp.eq_zero_of_mem_of_norm_sub_comp_lt_one (⊤ : Submodule ℂ H)
    (P:=ContinuousLinearMap.id ℂ H) (M:=A) (K:=J) (fun _ _ => rfl)
    (fun _ _ => Submodule.mem_top) hd Submodule.mem_top (by rw [map_sub,hxy,sub_self])

theorem finite_head_injective (o : Label) :
    Function.Injective (matrixCLM seriesWeight seriesWeight (returnHead o)) := by
  let H := Head seriesWeight
  let _ : FiniteDimensional ℂ H :=
    FiniteDimensional.of_injective (lpOneAlg.toRealSeqₗ (𝕜:=ℂ)
      (E:=WeightedScalar ℂ seriesWeight)) (fun _ _ h => lpOneAlg.ext_toRealSeq h)
  exact detector_from_product _ _ ((finite_derivative_defect o).trans_lt (show (1:ℝ)/1000<1 by norm_num))

def assembleHead (v : Fin dim → ℂ) : Head seriesWeight := ∑ j, lpOneAlg.single j (v j)

theorem assembleHead_coeff (v : Fin dim → ℂ) (i : Fin dim) :
    lpOneAlg.toRealSeq (assembleHead v) i = v i := by
  change lpOneAlg.coeffCLM (E:=WeightedScalar ℂ seriesWeight) i (assembleHead v) = v i
  simp only [assembleHead,map_sum,lpOneAlg.coeffCLM_apply,lpOneAlg.toRealSeq_single]
  simp

theorem finite_zero_detector (o : Label) (v : Fin dim → ℂ)
    (h : ∀ i, ∑ j, returnHead o i j*v j=0) : v=0 := by
  have hz : matrixCLM seriesWeight seriesWeight (returnHead o) (assembleHead v) = 0 := by
    apply lpOneAlg.ext_toRealSeq; funext i
    rw [matrixCLM_coeff,lpOneAlg.toRealSeq_zero]
    simpa only [assembleHead_coeff,Pi.zero_apply] using h i
  have he : assembleHead v = 0 := finite_head_injective o (hz.trans (map_zero _).symm)
  funext i
  have := congrArg (fun a : Head seriesWeight => lpOneAlg.toRealSeq a i) he
  simpa [assembleHead_coeff,lpOneAlg.toRealSeq_zero] using this

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
