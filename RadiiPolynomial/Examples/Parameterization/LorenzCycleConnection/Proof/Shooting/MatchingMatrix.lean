import RadiiPolynomial.Operators.Matrix.SupNorm

import RadiiPolynomial.Core.Theorem

import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Field

/-! A sparse inverse witness checked in the sup norm. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open Matrix Finset

abbrev matrixOperator {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := RadiiPolynomial.matCLM A

@[simp] theorem matrixOperator_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : matrixOperator A x = A.mulVec x := by
  funext i
  exact RadiiPolynomial.matCLM_apply A x i

theorem matrix_opNorm_le_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (q : ℝ)
    (hq : 0 ≤ q) (h : ∀ i, ∑ j, |A i j| ≤ q) : ‖matrixOperator A‖ ≤ q :=
  RadiiPolynomial.opNorm_le_of_rowSum _ A (RadiiPolynomial.matCLM_apply A) hq
    (by simpa only [Real.norm_eq_abs] using h)

private theorem defect_op {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ContinuousLinearMap.id ℝ (Fin m → ℝ) - (matrixOperator B).comp (matrixOperator A) =
      matrixOperator (1 - B*A) := by
  ext x i
  exact (RadiiPolynomial.id_sub_matCLM_comp_apply (RadiiPolynomial.matCLM_apply A)
    B x i).trans (RadiiPolynomial.matCLM_apply (1 - B * A) x i).symm

def sparseMatrix {ι τ R : Type*} [Fintype τ] [DecidableEq ι] [AddCommMonoid R]
    (b : ι → τ → ι × R) : Matrix ι ι R :=
  fun i j => ∑ l, if (b i l).1=j then (b i l).2 else 0

theorem sparse_mul {ι τ R : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [Semiring R]
    (b : ι → τ → ι × R) (A : Matrix ι ι R) (i j : ι) :
    (sparseMatrix b * A) i j = ∑ l, (b i l).2 * A (b i l).1 j := by
  rw [Matrix.mul_apply]
  change (∑ k, (∑ l, if (b i l).1=k then (b i l).2 else 0) * A k j) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [ite_mul, zero_mul]
  simp

def integerDefect {ι τ : Type*} [Fintype τ] [DecidableEq ι]
    (a : Matrix ι ι ℤ) (b : ι → τ → ι × ℤ) (SA SB : ℤ) (i j : ι) : ℤ :=
  (if i=j then SA*SB else 0) - ∑ l, (b i l).2 * a (b i l).1 j

def decodedMatrix {ι : Type*} (a : Matrix ι ι ℤ) (SA : ℤ) : Matrix ι ι ℝ :=
  fun i j => (a i j : ℝ) / (SA : ℝ)

def decodedSparseMatrix {ι τ : Type*} [Fintype τ] [DecidableEq ι]
    (b : ι → τ → ι × ℤ) (SB : ℤ) : Matrix ι ι ℝ :=
  sparseMatrix fun i l => ((b i l).1, ((b i l).2 : ℝ) / (SB : ℝ))

private theorem decoded_defect {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (a : Matrix ι ι ℤ) (b : ι → τ → ι × ℤ) (SA SB : ℤ)
    (ha : 0 < SA) (hb : 0 < SB) (i j : ι) :
    (1 - decodedSparseMatrix b SB * decodedMatrix a SA) i j =
      (integerDefect a b SA SB i j : ℝ) / ((SA*SB : ℤ) : ℝ) := by
  rw [Matrix.sub_apply,Matrix.one_apply,decodedSparseMatrix,sparse_mul,integerDefect]
  simp only [decodedMatrix,Int.cast_sub, Int.cast_sum,Int.cast_mul]
  have hSA : (SA:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hSB : (SB:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he (l : τ) : ((b i l).2 : ℝ) / (SB : ℝ) * ((a (b i l).1 j : ℝ) / (SA : ℝ)) =
      (((b i l).2 : ℝ) * (a (b i l).1 j : ℝ))/((SA:ℝ)*(SB:ℝ)) := by
    field_simp
  simp_rw [he, ← Finset.sum_div]
  by_cases hij : i=j
  · simp only [ite_eq_left hij,Int.cast_mul]
    field_simp
  · simp only [ite_eq_right hij,Int.cast_zero,zero_sub,neg_div]

/-- A checked scaled integer row mass proves injectivity of the
actual decoded preconditioner. -/
theorem decoded_injective_of_defect {m : ℕ} {τ : Type*} [Fintype τ]
    (a : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → τ → Fin m × ℤ) (SA SB n : ℤ)
    (ha : 0 < SA) (hb : 0 < SB) (hn : 1 < n)
    (hMass : ∀ i, n * (∑ j, |integerDefect a b SA SB i j|) ≤ SA * SB) :
    Function.Injective (matrixOperator (decodedMatrix a SA)) := by
  have hD : (0:ℝ) < ((SA*SB:ℤ):ℝ) := by exact_mod_cast mul_pos ha hb
  have hN : (1:ℝ) < n := by exact_mod_cast hn
  have hr : ∀ i, ∑ j, |(1 - decodedSparseMatrix b SB * decodedMatrix a SA) i j| ≤ 1/(n:ℝ) := by
    intro i
    simp_rw [decoded_defect a b SA SB ha hb,abs_div,abs_of_pos hD,← Finset.sum_div]
    have hM : (n:ℝ) * (∑ j, |(integerDefect a b SA SB i j : ℝ)|) ≤ ((SA*SB:ℤ):ℝ) := by
      exact_mod_cast hMass i
    exact (div_le_div_iff₀ hD (zero_lt_one.trans hN)).mpr (by simpa [mul_comm] using hM)
  have hsmall : ‖ContinuousLinearMap.id ℝ (Fin m → ℝ) -
      (matrixOperator (decodedSparseMatrix b SB)).comp (matrixOperator (decodedMatrix a SA))‖ < 1 := by
    rw [defect_op]
    exact (matrix_opNorm_le_rows _ _ (by positivity) hr).trans_lt
      ((div_lt_one (zero_lt_one.trans hN)).mpr hN)
  obtain ⟨u, hu⟩ := RadiiPolynomial.isUnit_right_of_norm_id_sub_comp_lt_one hsmall
  rw [←hu]
  exact (ContinuousLinearEquiv.unitsEquiv ℝ (Fin m → ℝ) u).injective

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
