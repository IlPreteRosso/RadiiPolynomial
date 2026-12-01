import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Basic

/-! The finite time head is a matrix over the parameter coefficient algebra.
The same column estimate and evaluation square apply even though the
coefficient family is infinite-dimensional in its parameter index. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix

open scoped BigOperators

theorem sum_norm_mulVec_le {R I J : Type*} [NormedRing R] [Fintype I] [Fintype J]
    (A : Matrix I J R) (x : J → R) (u : I → ℝ) (v : J → ℝ) (C : ℝ)
    (hu : ∀ i, 0 ≤ u i)
    (hcols : ∀ j, ∑ i, u i * ‖A i j‖ ≤ C * v j) :
    ∑ i, u i * ‖A.mulVec x i‖ ≤ C * ∑ j, v j * ‖x j‖ := by
  calc
    ∑ i, u i * ‖A.mulVec x i‖
        ≤ ∑ i, u i * ∑ j, ‖A i j‖ * ‖x j‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hu i)
          rw [Matrix.mulVec, dotProduct]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le _ _)
    _ = ∑ j, (∑ i, u i * ‖A i j‖) * ‖x j‖ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]
    _ ≤ ∑ j, (C * v j) * ‖x j‖ :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcols j) (norm_nonneg _))
    _ = C * ∑ j, v j * ‖x j‖ := by simp only [Finset.mul_sum, mul_assoc]

section BoundedHead

open scoped ENNReal

variable {R I J : Type*} [NormedRing R] [NormedSpace ℂ R] [SMulCommClass ℂ R R]
  [Fintype I] [Fintype J]

omit [NormedSpace ℂ R] [SMulCommClass ℂ R R] in
private theorem norm_sumOnRows {K : Type*} [Fintype K] (x : PiLp 1 (fun _ : K => R)) :
    ‖x‖ = ∑ k, ‖x k‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  norm_num

/-- Bounded matrix action on norm-normalized time rows with a Banach
parameter coefficient in each row. -/
noncomputable def headMulVec (A : Matrix I J R) (C : ℝ)
    (hcols : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    PiLp 1 (fun _ : J => R) →L[ℂ] PiLp 1 (fun _ : I => R) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 1 (A.mulVec x.ofLp)
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 1
        exact Matrix.mulVec_add A x.ofLp y.ofLp
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 1
        exact Matrix.mulVec_smul A c x.ofLp }
    C (by
      intro x
      rw [norm_sumOnRows, norm_sumOnRows]
      change (∑ i, ‖A.mulVec x.ofLp i‖) ≤ C * ∑ j, ‖x.ofLp j‖
      simpa only [one_mul] using
        sum_norm_mulVec_le A x.ofLp (fun _ => 1) (fun _ => 1) C
          (fun _ => zero_le_one) (by simpa only [one_mul, mul_one] using hcols))

theorem norm_headMulVec_le (A : Matrix I J R) (C : ℝ) (hC : 0 ≤ C)
    (hcols : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    ‖headMulVec A C hcols‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end BoundedHead

end RadiiPolynomial.Examples.Marchal.Internal.HeadMatrix
