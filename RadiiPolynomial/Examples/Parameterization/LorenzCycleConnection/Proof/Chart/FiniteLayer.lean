import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FlatStage

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadNumeric

/-! Exact finite Fourier matrices on the head layer. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Matrix Finset

def headWeight (ν : PosReal) (j : Key) : ℝ := (ν:ℝ)^(mode j.val).natAbs

instance (ν : PosReal) : PosWeight (headWeight ν) := ⟨fun _=>pow_pos ν.coe_pos _⟩

abbrev FiniteLayer (ν : PosReal) :=
  lpOneAlg Key (WeightedScalar ℂ (headWeight ν))

def matColumn (ν : PosReal) (A : Matrix Key Key ℂ) (j : Key) : FiniteLayer ν :=
  ∑ i : Key, single i (A i j)

theorem matColumn_coeff (ν : PosReal) (A : Matrix Key Key ℂ) (i j : Key) :
    toRealSeq (matColumn ν A j) i=A i j := by
  rw [matColumn,toRealSeq_finset_sum]
  simp [toRealSeq_single]

def matCLM (ν : PosReal) (A : Matrix Key Key ℂ) : FiniteLayer ν→L[ℂ] FiniteLayer ν :=
  ∑ j : Key, (coeffCLM j).smulRight (matColumn ν A j)

theorem matCLM_rows (ν : PosReal) (A : Matrix Key Key ℂ) (x : FiniteLayer ν) :
    toRealSeq (matCLM ν A x)=A.mulVec (toRealSeq x) := by
  funext i
  simp only [matCLM,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,coeffCLM_apply,
    toRealSeq_finset_sum,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,matColumn_coeff,
    Matrix.mulVec,dotProduct,mul_comm]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
