import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreNatural
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadReadOperator

/-! Evaluation at a parameter respects the actual archived return and the
bounded recurrence, including the signed head phases and the swapped tail. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1250000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def parameterValueAlg (θ : ℝ) : Parameters→A[ℂ]ℂ :=
  liftAlgHom (phase θ) 1
    (fun n => by rw [phase_norm,WeightedScalar.fiberTrivialization_weight]; simp [parameterWeight,unitWeight])
    (by simp [phase]) (phase_additive_modes θ)

theorem parameterValueAlg_readback (θ : ℝ) :
    (parameterValueAlg θ).toContinuousLinearMap=parameterValue θ := by
  apply continuousLinearMap_ext
  intro n
  change parameterValueAlg θ (single n 1)=parameterValue θ (single n 1)
  rw [parameterValueAlg,liftAlgHom_single,parameterValue,liftCLM_single,one_smul]

theorem partialEval_timeInsert (θ : ℝ) (k : ℤ) (v : Parameters) :
    partialEval θ (timeInsert k v)=single k (parameterValue θ v) := by
  let S : ℂ→L[ℂ]FourierL1 sourceWeight :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (single k (1:ℂ))
  have hs (c : ℂ) : S c=single k c := by
    unfold S
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,←single_smul]
  have he : (partialEval θ).comp (timeInsert k)=S.comp (parameterValue θ) := by
    apply continuousLinearMap_ext
    intro n
    change partialEval θ (timeInsert k (single n 1))=S (parameterValue θ (single n 1))
    rw [timeInsert,liftCLM_single,one_smul,partialEval_atom,hs,parameterValue,liftCLM_single,one_smul]
  exact (DFunLike.congr_fun he v).trans (hs _)

theorem compress_fibre_congr (θ : ℝ) (x y : Ambient)
    (h : ∀ j, partialEval θ (x j)=partialEval θ (y j)) (i : Fin activeRows) :
    parameterValue θ (compress x i)=parameterValue θ (compress y i) := by
  rw [compress_projection,compress_projection]
  have hSel (k : ℤ) : parameterValue θ (selectTime k (x (headRow i).1))=
      parameterValue θ (selectTime k (y (headRow i).1)) := by
    rw [←partialEval_coefficient,←partialEval_coefficient,h]
  unfold extractLane
  dsimp only
  split_ifs <;> simp only [add_apply,smul_apply,map_add,map_smul,hSel]

theorem expand_fibre_congr (θ : ℝ) (x y : Head)
    (h : ∀ i, parameterValue θ (x i)=parameterValue θ (y i)) (j : Fin 10) :
    partialEval θ (expand x j)=partialEval θ (expand y j) := by
  have hCol (i : Fin activeRows) :
      partialEval θ (expandCol i (x i) j)=partialEval θ (expandCol i (y i) j) := by
    unfold expandCol
    dsimp only [ContinuousLinearMap.comp_apply,smul_apply]
    by_cases hj : j=(headRow i).1
    · subst j
      simp only [injectL_apply,PiLp.single_eq_same]
      unfold laneInsert
      dsimp only
      split_ifs <;> simp only [add_apply,smul_apply,map_add,map_smul,partialEval_timeInsert,h]
    · simp [hj]
  unfold expand
  rw [sum_apply,sum_apply]
  change partialEval θ ((PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j) (∑ i, expandCol i (x i))) =
    partialEval θ ((PiLp.proj (𝕜 := ℂ) 1 (fun _ : Fin 10 => Family) j) (∑ i, expandCol i (y i)))
  simp only [map_sum,PiLp.proj_apply,hCol]

theorem archivedHead_fibre_congr (θ : ℝ) (x y : Head)
    (h : ∀ i, parameterValue θ (x i)=parameterValue θ (y i)) (j : Fin activeRows) :
    parameterValue θ (archivedHeadApply x j)=parameterValue θ (archivedHeadApply y j) := by
  have hMul (a b : Parameters) :
      parameterValue θ (a*b)=parameterValue θ a*parameterValue θ b := by
    rw [←parameterValueAlg_readback]
    exact map_mul (parameterValueAlg θ) a b
  change parameterValue θ (∑ i, archivedMatrix j i*x i)=
    parameterValue θ (∑ i, archivedMatrix j i*y i)
  simp only [map_sum,hMul,h]

theorem sourceReturn_fibre_congr (θ : ℝ) (x y : Ambient)
    (h : ∀ j, partialEval θ (x j)=partialEval θ (y j)) (j : Fin 10) :
    partialEval θ (sourceReturn x j)=partialEval θ (sourceReturn y j) := by
  have hTail : partialEval θ (actualTail x j)=partialEval θ (actualTail y j) := by
    rw [actualTail_at,actualTail_at]
    split_ifs
    · have hc (s : Family) :
          partialEval θ (tailDiag s)=tailInverse sourceWeight (partialEval θ s) :=
        DFunLike.congr_fun (partialEval_tail θ) s
      rw [hc,hc,h]
    · rfl
  have hR (x : Ambient) : sourceReturn x=expand (archivedHeadApply (compress x))+actualTail x := by
    simpa only [archivedHeadApply,archivedHeadLinear,Matrix.mulVecLin_apply] using sourceReturn_readback x
  rw [hR,hR]
  change partialEval θ (expand (archivedHeadApply (compress x)) j+actualTail x j)=
    partialEval θ (expand (archivedHeadApply (compress y)) j+actualTail y j)
  rw [map_add,map_add,hTail,expand_fibre_congr θ _ _
    (archivedHead_fibre_congr θ _ _ (compress_fibre_congr θ x y h)) j]

theorem boundedRaw_fibre_congr (θ : ℝ) (x y : Ambient)
    (h : ∀ j, partialEval θ (x j)=partialEval θ (y j)) (j : Fin 10) :
    partialEval θ (boundedRaw x j)=partialEval θ (boundedRaw y j) := by
  have hD (j : Fin 10) :
      partialEval θ (finiteDeriv (x j))=partialEval θ (finiteDeriv (y j)) := by
    unfold finiteDeriv
    rw [partialEval_retainedDiag θ _ _ _ derivSymbol_le,
      partialEval_retainedDiag θ _ _ _ derivSymbol_le,h]
  have hL := lowerOrder_fibre_congr θ (fun j => x j) (fun j => y j) h
  change partialEval θ (truncateDerivative x j+lowerWords exactDelta x j)=
    partialEval θ (truncateDerivative y j+lowerWords exactDelta y j)
  rw [exactLowerWords,exactLowerWords,map_add,map_add,hL]
  apply congrArg (·+_)
  fin_cases j <;> simp [truncateDerivative,hD]

theorem stepAmbient_fibre_congr (θ : ℝ) (x y : Ambient)
    (h : ∀ j, partialEval θ (x j)=partialEval θ (y j)) (j : Fin 10) :
    partialEval θ (stepAmbient x j)=partialEval θ (stepAmbient y j) := by
  have hHigh : partialEval θ (highInput x j)=partialEval θ (highInput y j) := by
    change partialEval θ (if j.val<3 then 0 else highProject (x j))=
      partialEval θ (if j.val<3 then 0 else highProject (y j))
    split_ifs
    · rfl
    · unfold highProject
      have hD (k : ℤ) : ‖(if 70<k.natAbs then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
      rw [partialEval_retainedDiag θ _ _ _ hD,partialEval_retainedDiag θ _ _ _ hD,h]
  change partialEval θ (highInput x j+sourceReturn (boundedRaw x) j)=
    partialEval θ (highInput y j+sourceReturn (boundedRaw y) j)
  rw [map_add,map_add,hHigh,sourceReturn_fibre_congr θ _ _ (boundedRaw_fibre_congr θ x y h) j]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
