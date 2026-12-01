import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointFibreBounds

/-! The exact Lagrange state has the required spatial marks and finite support. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal Metric
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem endpoint_marks : hasFibreMarks exactEndpointFibre := by
  constructor
  · intro j k hj
    change toRealSeq (exactEndpointRows j) (-k)=reflectionSign j*toRealSeq (exactEndpointRows j) k
    rw [exactEndpoint_coefficient,exactEndpoint_coefficient]
    apply Complex.ext <;> fin_cases j <;>
      simp [endpointAxes,reflectionSign,Fin.isValue,Int.natAbs_neg] at *
    all_goals try split_ifs
    all_goals try omega
    all_goals ring
  · intro j k hk
    change toRealSeq (exactEndpointRows j) k=0
    rw [exactEndpoint_coefficient]
    apply Complex.ext <;> fin_cases j <;> norm_num [allowedMode,Fin.isValue] at hk <;>
      simp [endpointAxes]
    all_goals try split_ifs
    all_goals try omega
    all_goals rfl

theorem endpoint_rows_high_zero (j : Fin 10) (k : ℤ) (hk : 70<k.natAbs) :
    toRealSeq (exactEndpointRows j) k=0 := by
  rw [exactEndpoint_coefficient]
  have h0 : k≠0 := by omega
  have h1 : k.natAbs≠1 := by omega
  have h2 : k.natAbs≠2 := by omega
  fin_cases j <;> simp [endpointAxes,h0,h1,h2] <;> rfl


end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
