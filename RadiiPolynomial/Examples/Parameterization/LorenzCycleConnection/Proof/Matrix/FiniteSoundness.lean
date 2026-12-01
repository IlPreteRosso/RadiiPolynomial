import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances

import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.LinearLift

import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic

open scoped BigOperators Matrix
open RadiiPolynomial

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness

noncomputable section

variable {n : ℕ}
abbrev Head (w : Fin n → ℝ) [PosWeight w] := lpOneAlg (Fin n) (WeightedScalar ℂ w)

def column (w : Fin n → ℝ) [PosWeight w] (A : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) : Head w := ∑ i, lpOneAlg.single i (A i j)

/-- A finite matrix between two independently weighted l1 carriers. -/
def matrixCLM (v w : Fin n → ℝ) [PosWeight v] [PosWeight w]
    (A : Matrix (Fin n) (Fin n) ℂ) : Head v →L[ℂ] Head w :=
  ∑ j, (lpOneAlg.coeffCLM (E := WeightedScalar ℂ v) j).smulRight (column w A j)

theorem column_coeff (w : Fin n → ℝ) [PosWeight w]
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    lpOneAlg.toRealSeq (column w A j) i = A i j := by
  change lpOneAlg.coeffCLM (E := WeightedScalar ℂ w) i (∑ k, lpOneAlg.single k (A k j)) = _
  simp only [map_sum, lpOneAlg.coeffCLM_apply, lpOneAlg.toRealSeq_single]
  simp

theorem matrixCLM_coeff (v w : Fin n → ℝ) [PosWeight v] [PosWeight w]
    (A : Matrix (Fin n) (Fin n) ℂ) (x : Head v) (i : Fin n) :
    lpOneAlg.toRealSeq (matrixCLM v w A x) i = ∑ j, A i j * lpOneAlg.toRealSeq x j := by
  change lpOneAlg.coeffCLM (E := WeightedScalar ℂ w) i (matrixCLM v w A x) = _
  simp only [matrixCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    map_sum, map_smul, lpOneAlg.coeffCLM_apply, smul_eq_mul, column_coeff]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem matrixCLM_single (v w : Fin n → ℝ) [PosWeight v] [PosWeight w]
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    matrixCLM v w A (lpOneAlg.single j 1) = column w A j := by
  apply lpOneAlg.ext_toRealSeq
  funext i
  simp [matrixCLM_coeff, lpOneAlg.toRealSeq_single, column_coeff]

theorem norm_column_le (w : Fin n → ℝ) [PosWeight w]
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ‖column w A j‖ ≤ ∑ i, ‖A i j‖ * w i := by
  exact (norm_sum_le _ _).trans_eq (by simp [lpOneAlg.norm_single])

theorem norm_matrixCLM_le (v w : Fin n → ℝ) [PosWeight v] [PosWeight w]
    (A : Matrix (Fin n) (Fin n) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j, ∑ i, ‖A i j‖ * w i ≤ C * v j) :
    ‖matrixCLM v w A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  apply lpOneAlg.norm_le_of_cols
  intro j
  rw [matrixCLM_single, WeightedScalar.fiberTrivialization_weight]
  exact (norm_column_le w A j).trans (hcol j)

theorem matrixCLM_sub (v w : Fin n → ℝ) [PosWeight v] [PosWeight w]
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixCLM v w (A-B) = matrixCLM v w A - matrixCLM v w B := by
  apply ContinuousLinearMap.ext
  intro x
  apply lpOneAlg.ext_toRealSeq
  funext i
  simp [matrixCLM_coeff, lpOneAlg.toRealSeq_sub, Finset.sum_sub_distrib, sub_mul]

theorem matrixCLM_one (w : Fin n → ℝ) [PosWeight w] :
    matrixCLM w w (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ (Head w) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lpOneAlg.ext_toRealSeq
  funext i
  simp [matrixCLM_coeff, Matrix.one_apply]

theorem matrixCLM_mul (u v w : Fin n → ℝ) [PosWeight u] [PosWeight v] [PosWeight w]
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixCLM u w (A*B) = (matrixCLM v w A).comp (matrixCLM u v B) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lpOneAlg.ext_toRealSeq
  funext i
  simp only [ContinuousLinearMap.comp_apply, matrixCLM_coeff, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
