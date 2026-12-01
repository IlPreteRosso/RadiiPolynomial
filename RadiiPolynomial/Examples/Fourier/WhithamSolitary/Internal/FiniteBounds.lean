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
  ext1 x
  exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec x.ofLp M D)

theorem matrixCLM_sub {n : ℕ} (M D : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM M - matrixCLM D = matrixCLM (M-D) := by
  ext1 x
  change WithLp.toLp 2 (M *ᵥ x.ofLp) - WithLp.toLp 2 (D *ᵥ x.ofLp) =
    WithLp.toLp 2 ((M-D) *ᵥ x.ofLp)
  rw [Matrix.sub_mulVec, WithLp.toLp_sub]

theorem matrixCLM_one (n : ℕ) : matrixCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext1 x
  exact congrArg (WithLp.toLp 2) (Matrix.one_mulVec x.ofLp)

def frobeniusSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j)^2

theorem matrixCLM_norm_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matrixCLM M‖ ≤ Real.sqrt (frobeniusSq M) := by
  apply (matrixCLM M).opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have hF : 0 ≤ frobeniusSq M := by unfold frobeniusSq; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt hF, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i, (∑ j, M i j * x j)^2 := by simp only [Real.norm_eq_abs, sq_abs, matrixCLM_apply]
    _ ≤ ∑ i, (∑ j, (M i j)^2)*(∑ j, (x j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp [frobeniusSq, Finset.sum_mul, Real.norm_eq_abs, sq_abs]

theorem finiteDefect_le_frobenius (m : GraphModel) (p : WaveData)
    (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) :
    finiteDefect m p B ≤ Real.sqrt (frobeniusSq (1-normalizedMatrix B * finiteReference m p)) := by
  unfold finiteDefect
  rw [matrixCLM_comp, ← matrixCLM_one (p.order+1), matrixCLM_sub]
  exact matrixCLM_norm_le_frobenius _

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
