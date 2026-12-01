import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.FiniteSoundness

import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open scoped BigOperators Matrix ComplexOrder
open RadiiPolynomial

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness

variable {n : ℕ}

/-- Exact Gaussian integer numerators divided by a positive integer scale. -/
noncomputable def decodeMatrix (q : ℕ) (A : Matrix (Fin n) (Fin n) GaussianInt) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j : ℂ) / q

theorem decodeMatrix_mul (a b : ℕ) (A B : Matrix (Fin n) (Fin n) GaussianInt) :
    decodeMatrix (a*b) (A*B) = decodeMatrix a A * decodeMatrix b B := by
  ext i j
  change GaussianInt.toComplex (∑ k, A i k * B k j) / ((a*b : ℕ) : ℂ) =
    ∑ k, ((A i k : ℂ)/(a : ℂ))*((B k j : ℂ)/(b : ℂ))
  simp only [map_sum, map_mul, Nat.cast_mul, div_mul_div_comm, Finset.sum_div]

def numeratorDefect (a b : ℕ) (A B : Matrix (Fin n) (Fin n) GaussianInt) :
    Matrix (Fin n) (Fin n) GaussianInt :=
  fun i j => (if i=j then (a*b : GaussianInt) else 0) - (A*B) i j

theorem decode_numeratorDefect (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (A B : Matrix (Fin n) (Fin n) GaussianInt) :
    decodeMatrix (a*b) (numeratorDefect a b A B) = 1 - decodeMatrix a A * decodeMatrix b B := by
  rw [← decodeMatrix_mul]
  ext i j
  simp only [decodeMatrix, numeratorDefect, Matrix.sub_apply,
    GaussianInt.toComplex_sub, sub_div]
  congr 1
  by_cases h : i = j
  · subst j
    simp [map_mul, map_natCast, Nat.ne_of_gt ha, Nat.ne_of_gt hb]
  · simp [h, GaussianInt.toComplex_zero]

/-- A squared integer comparison is a sound complex modulus majorant. -/
theorem gaussian_modulus_bound (z : GaussianInt) (c : ℕ)
    (h : z.norm ≤ (c : ℤ)^2) : ‖(z : ℂ)‖ ≤ (c : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg c)).mp
  rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm]
  exact_mod_cast h

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
