import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.RawRowsReadback
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-! The parameter evaluation is multiplicative and the graph
derivative survives taking a parameter fibre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem partialEvalAlg_readback (θ : ℝ) : (partialEvalAlg θ).toContinuousLinearMap=partialEval θ :=
  evalSndAlg_toContinuousLinearMap timeWeight parameterWeight (phase θ) (by simp [phase])
    (phase_additive_modes θ) (fun n => (phase_norm θ n).le)

def parameterValue (θ : ℝ) : Parameters →L[ℂ] ℂ :=
  liftCLM (phase θ) 1 (fun n => by
    rw [phase_norm,WeightedScalar.fiberTrivialization_weight]
    simp [parameterWeight,unitWeight])

theorem partialEval_coefficient (θ : ℝ) (k : ℤ) (f : Family) :
    toRealSeq (partialEval θ f) k=parameterValue θ (selectTime k f) := by
  rw [(hasSum_row_of_evalSnd_single (phase θ) (partialEval θ) (partialEval_atom θ) f k).tsum_eq.symm,
    parameterValue, liftCLM_apply]
  simp only [selectTime_coeff, smul_eq_mul]

theorem partialEval_graphDerivative (θ : ℝ) (f d : Family)
    (hd : toRealSeq d=timeDeriv f) :
    toRealSeq (partialEval θ d) = derivCoeff (toRealSeq (partialEval θ f)) := by
  funext k
  have row (x : Family) := hasSum_row_of_evalSnd_single (phase θ) (partialEval θ) (partialEval_atom θ) x k
  exact (row d).unique <| ((row f).mul_left (I * (k : ℂ))).congr_fun fun n => by
    rw [congrFun hd (k, n), timeDeriv, mul_assoc]

theorem physical_derivative_of_raw_zero (x : RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.State)
    (hx : ∀ i p, rawResidual x i p=0) (i : Fin 10) (hi : 3 ≤ i.val) (θ t : ℝ) :
    ∃ d : Family,
      toRealSeq d=timeDeriv (x i) ∧
      HasDerivAt (realization (toRealSeq (partialEval θ (x i))))
        (realization (toRealSeq (partialEval θ d)) t) t := by
  obtain ⟨d,hd⟩ := derivative_mem_of_raw_zero x hx i hi
  have hGraph := partialEval_graphDerivative θ (x i) d hd
  have hs : Summable (fun k => ‖derivCoeff (toRealSeq (partialEval θ (x i))) k‖) := by
    rw [←hGraph]
    exact WeightedLp.Bilateral.summable_norm_toRealSeq sourceWeight (partialEval θ d)
  refine ⟨d,hd,?_⟩
  rw [hGraph]
  exact hasDerivAt_realization hs t

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
