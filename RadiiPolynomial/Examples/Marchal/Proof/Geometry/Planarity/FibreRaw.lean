import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreResidualReadback

/-! The raw Fourier equations of an entire parameter fibre. Time
differentiation is used only coefficientwise. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)
open scoped Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def fibreDerivativeRows (y : Fibre) (j : Fin 10) (k : ℤ) : ℂ :=
  let d (f : FourierL1 sourceWeight) := I * (k : ℂ) * toRealSeq f k
  ![0, 0, 0, d (y 6), d (y 7), d (y 8), d (y 3), d (y 4), d (y 5), d (y 9)] j

def fibreRaw (θ : ℝ) (y : Fibre) (j : Fin 10) (k : ℤ) : ℂ :=
  fibreDerivativeRows y j k + toRealSeq (fibreLowerOrder θ y j) k

theorem partialEval_lowerOrder (θ : ℝ) (x : Ambient) (j : Fin 10) :
    partialEval θ (lowerOrder (fun i => x i) j) =
      fibreLowerOrder θ (fibrePoint θ x) j := by
  have hD (f : Family) : partialEval θ (finiteDeriv f)=fibreFiniteDeriv (partialEval θ f) :=
    partialEval_retainedDiag θ _ _ _ _
  have hTr :
      partialEval θ (truncateDerivative x j) =
        (![0,0,0,fibreFiniteDeriv (fibrePoint θ x 6),fibreFiniteDeriv (fibrePoint θ x 7),
          fibreFiniteDeriv (fibrePoint θ x 8),fibreFiniteDeriv (fibrePoint θ x 3),
          fibreFiniteDeriv (fibrePoint θ x 4),fibreFiniteDeriv (fibrePoint θ x 5),
          fibreFiniteDeriv (fibrePoint θ x 9)] : Fin 10 → FourierL1 sourceWeight) j := by
    fin_cases j <;> simp [truncateDerivative,hD,fibrePoint]
  have h := partialEval_boundedRaw θ x j
  change partialEval θ (truncateDerivative x j + lowerWords exactDelta x j) = _ at h
  rw [exactLowerWords,map_add,hTr] at h
  exact add_left_cancel h

/-- At fixed time mode, the raw row is a bounded sequence in the parameter
index. No common bound in the time index is used. -/
def parameterRawRow (x : Ambient) (j : Fin 10) (k : ℤ) : Parameters :=
  let d (f : Family) := (I * (k : ℂ)) • selectTime k f
  (![0,0,0,d (x 6),d (x 7),d (x 8),d (x 3),d (x 4),d (x 5),d (x 9)] :
    Fin 10 → Parameters) j + selectTime k (lowerOrder (fun i => x i) j)

theorem parameterRawRow_coeff (x : Ambient) (j : Fin 10) (k n : ℤ) :
    toRealSeq (parameterRawRow x j k) n = rawResidual (fun i => x i) j (k,n) := by
  simp only [parameterRawRow,rawResidual,toRealSeq_add,Pi.add_apply,selectTime_coeff]
  congr 1
  fin_cases j <;> simp [derivativeRows,timeDeriv,toRealSeq_smul,selectTime_coeff,toRealSeq_zero]

theorem parameterRawRow_eval (θ : ℝ) (x : Ambient) (j : Fin 10) (k : ℤ) :
    parameterValue θ (parameterRawRow x j k) = fibreRaw θ (fibrePoint θ x) j k := by
  rw [parameterRawRow,fibreRaw,map_add,← partialEval_coefficient,partialEval_lowerOrder]
  congr 1
  fin_cases j <;>
    simp [fibreDerivativeRows,fibrePoint, map_smul,smul_eq_mul,partialEval_coefficient]

theorem global_raw_fibre_zero (θ : ℝ) (x : ClosedState)
    (hRaw : ∀ j p, rawResidual (fun i => x.val i) j p=0) :
    ∀ j k, fibreRaw θ (fibrePoint θ x.val) j k=0 := by
  intro j k
  have hs : parameterRawRow x.val j k=0 := by
    apply ext_toRealSeq
    funext n
    rw [parameterRawRow_coeff,hRaw,toRealSeq_zero,Pi.zero_apply]
  rw [←parameterRawRow_eval,hs,map_zero]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
