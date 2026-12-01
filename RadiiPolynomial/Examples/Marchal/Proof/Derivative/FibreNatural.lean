import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization

/-! Bounded retained-frequency operators commute with parameter
evaluation on the Fourier–Chebyshev product. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
theorem partialEval_retainedDiag (θ : ℝ) (f : Family) (d : ℤ→ℂ) (C : ℝ)
    (h : ∀ k, ‖d k‖ ≤ C) :
    partialEval θ (diagCLM (fun p => d p.1) C (fun p => h p.1) f) =
      diagCLM d C h (partialEval θ f) :=
  DFunLike.congr_fun
    (comp_fstDiag_eq_of_evalSnd_single (phase θ) (partialEval θ) (partialEval_atom θ) d C h) f

def fibreReflect : FourierL1 sourceWeight →A[ℂ] FourierL1 sourceWeight :=
  refl (fun k => by
    rw [WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight]
    simp)

theorem partialEval_timeReflect (θ : ℝ) (f : Family) :
    partialEval θ (timeReflect f)=fibreReflect (partialEval θ f) := by
  have he : (partialEval θ).comp timeReflect.toContinuousLinearMap =
      fibreReflect.toContinuousLinearMap.comp (partialEval θ) := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change partialEval θ (timeReflect (single (k,n) 1))=
      fibreReflect (partialEval θ (single (k,n) 1))
    rw [timeReflect_unit,partialEval_atom,partialEval_atom,single_smul (-k),
      single_smul k,map_smul,fibreReflect,refl_single]
  exact DFunLike.congr_fun he f

def fibreAtTimeZero : FourierL1 sourceWeight →L[ℂ] FourierL1 sourceWeight :=
  (scalarTimeEval 0).toContinuousLinearMap.smulRight (single 0 1)

theorem partialEval_atTimeZero (θ : ℝ) (f : Family) :
    partialEval θ (atTimeZero f)=fibreAtTimeZero (partialEval θ f) := by
  let A : Family→L[ℂ]Family :=
    (embSnd timeWeight parameterWeight).toContinuousLinearMap.comp timeZero.toContinuousLinearMap
  have he : (partialEval θ).comp A=fibreAtTimeZero.comp (partialEval θ) := by
    apply continuousLinearMap_ext
    rintro ⟨k,n⟩
    change partialEval θ (atTimeZero (single (k,n) 1))=
      fibreAtTimeZero (partialEval θ (single (k,n) 1))
    rw [atTimeZero_single,partialEval_atom,partialEval_atom,fibreAtTimeZero,
      ContinuousLinearMap.smulRight_apply]
    change single 0 (phase θ n) = scalarTimeEval 0 (single k (phase θ n)) • single 0 1
    rw [single_smul k,map_smul,scalarTimeEval,liftAlgHom_single,single_smul 0]
    simp [phase]
  exact DFunLike.congr_fun he f

theorem lowerOrder_fibre_congr (θ : ℝ) (x y : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (h : ∀ j, partialEval θ (x j)=partialEval θ (y j)) (j : Fin 10) :
    partialEval θ (lowerOrder x j)=partialEval θ (lowerOrder y j) := by
  have mul (x y : Family) : partialEval θ (x*y)=partialEval θ x*partialEval θ y := by
    rw [←partialEvalAlg_readback]
    exact map_mul (partialEvalAlg θ) x y
  have pow (x : Family) (n : ℕ) : partialEval θ (x^n)=partialEval θ x^n := by
    rw [←partialEvalAlg_readback]
    exact map_pow (partialEvalAlg θ) x n
  have shift (s : ℝ) (j : Fin 10) :
      partialEval θ (timeShift s (x j))=partialEval θ (timeShift s (y j)) := by
    unfold timeShift
    have hd (k : ℤ) : ‖phase s k‖ ≤ 1 := (phase_norm s k).le
    rw [partialEval_retainedDiag θ _ _ _ hd,partialEval_retainedDiag θ _ _ _ hd,h]
  have hδ (s : ℝ) (j : Fin 10) :
      partialEval θ (delta s (x j))=partialEval θ (delta s (y j)) := by
    rw [delta,delta,map_sub,map_sub,h,shift]
  have hMean (j : Fin 10) : partialEval θ (timeMean (x j))=
      partialEval θ (timeMean (y j)) := by
    unfold timeMean
    have hd (k : ℤ) : ‖(if k=0 then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
    rw [partialEval_retainedDiag θ _ _ _ hd,partialEval_retainedDiag θ _ _ _ hd,h]
  fin_cases j <;>
    simp [lowerOrder,map_add,map_sub,map_neg,mul,pow,h,partialEval_atTimeZero,
      partialEval_timeReflect,hMean,hδ]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
