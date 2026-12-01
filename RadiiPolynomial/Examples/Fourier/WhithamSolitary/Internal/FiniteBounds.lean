import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteModel
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
open ContinuousLinearMap
open scoped Matrix

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem matrixCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixCLM M x i = ∑ j, M i j * x j := rfl

theorem matrixCLM_comp {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) :
    (matrixCLM M).comp (matrixCLM D) = matrixCLM (M*D) := by
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ)).map_mul M D).symm

theorem matrixCLM_sub {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM M - matrixCLM D = matrixCLM (M-D) := by
  exact (map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)) M D).symm

theorem matrixCLM_one (n : ℕ) : matrixCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  exact (map_one (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n))).trans rfl

def frobeniusSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j)^2

open scoped Matrix.Norms.Frobenius in
theorem matrixCLM_norm_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matrixCLM M‖ ≤ Real.sqrt (frobeniusSq M) := by
  have hM : ‖M‖ = Real.sqrt (frobeniusSq M) := by
    simp [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, frobeniusSq,
      Real.norm_eq_abs, sq_abs]
  rw [← hM]
  apply (matrixCLM M).opNorm_le_bound (norm_nonneg _)
  intro x
  have hCol : M * Matrix.replicateCol Unit x.ofLp =
      Matrix.replicateCol Unit (matrixCLM M x).ofLp := rfl
  simpa only [hCol, Matrix.frobenius_norm_replicateCol, WithLp.toLp_ofLp] using
    Matrix.frobenius_norm_mul M (Matrix.replicateCol Unit x.ofLp)

theorem finiteDefect_le_frobenius (m : GraphModel) (p : WaveData)
    (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) :
    finiteDefect m p B ≤ Real.sqrt (frobeniusSq (1-normalizedMatrix B * finiteReference m p)) := by
  unfold finiteDefect
  rw [matrixCLM_comp, ← matrixCLM_one (p.order+1), matrixCLM_sub]
  exact matrixCLM_norm_le_frobenius _

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
