import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.HeadProj

/-!
# Book §10.1 Helmholtz–Duffing as a first-order system: block operators and head diagonals

Two families of small operator facts used by the system certificate of this folder. They are
stated in general (any finite index of components, any frame) and are candidates for the library;
nothing here is specific to the Duffing data.

* **Block operators on a finite product.** A matrix of operators `T : ι → ι → (V →L[𝕜] V)` acts
  on `ι → V` by `(T v) i = ∑ j, T i j (v j)` (`blockOp`, `blockOp_apply`). In the maximum norm an
  operator that acts by a matrix of blocks has norm at most `B` once every row sum of the block
  norms is at most `B` (`opNorm_le_of_apply_eq_sum`).
* **Head diagonals.** On `X = WeightedLp M E p` with a finite head `F`, the head diagonal
  `Λ_F(f) = diag(1_F f)` of a constant is a multiple of `P_F` (`headDiag_const`), a scalar factor
  of the symbol leaves the operator (`headDiag_const_mul`), `‖Λ_F(f)‖ ≤ C` when `‖f n‖ ≤ C` on `F`
  (`norm_headDiag_le`), and `‖P_F‖ ≤ 1` (`norm_headProj_le`).
-/

open scoped ENNReal NNReal

noncomputable section

namespace FourierDuffing.System

open RadiiPolynomial RadiiPolynomial.WeightedLp

/-! ### Block operators on a finite product -/

section Blocks

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **The block operator** of a matrix of operators `T : ι → ι → (V →L[𝕜] V)` on the finite
product `ι → V`: `(T v) i = ∑ j, T i j (v j)`. -/
def blockOp (T : ι → ι → V →L[𝕜] V) : (ι → V) →L[𝕜] (ι → V) :=
  ContinuousLinearMap.pi fun i => ∑ j, (T i j).comp (ContinuousLinearMap.proj j)

/-- The components of a block operator: `(T v) i = ∑ j, T i j (v j)`. -/
@[simp] theorem blockOp_apply (T : ι → ι → V →L[𝕜] V) (v : ι → V) (i : ι) :
    blockOp T v i = ∑ j, T i j (v j) := by
  simp only [blockOp, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- **The row-sum bound read on the action**: under the maximum norm, an operator `T` on `ι → V`
with `(T v) i = ∑ j, A i j (v j)` has `‖T‖ ≤ B` when `0 ≤ B` and `∑ j, ‖A i j‖ ≤ B` for every
row `i`. -/
theorem opNorm_le_of_apply_eq_sum (T : (ι → V) →L[𝕜] (ι → V)) (A : ι → ι → V →L[𝕜] V)
    (hT : ∀ v i, T v i = ∑ j, A i j (v j)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, ∑ j, ‖A i j‖ ≤ B) : ‖T‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB0 fun v =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (norm_nonneg v))).2 fun i => by
      rw [hT]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ((A i j).le_opNorm (v j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))).trans ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg v)

end Blocks

/-! ### Head diagonals -/

section HeadDiagonals

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : Finset M)

/-- The head diagonal of a constant symbol is a multiple of the head projection:
`Λ_F(c) = c P_F`. -/
theorem headDiag_const (c : 𝕜) :
    headDiag (E := E) (p := p) F (fun _ => c) = c • headProj (𝕜 := 𝕜) F :=
  ContinuousLinearMap.ext fun x => ext_coeff <| funext fun n => by
    rw [coeff_headDiag, smul_apply, coeff_smul, Pi.smul_apply, coeff_headProj,
      smul_eq_mul]
    split_ifs <;> simp

/-- A scalar factor of the symbol leaves the head diagonal: `Λ_F(c f) = c Λ_F(f)`. -/
theorem headDiag_const_mul (c : 𝕜) (f : M → 𝕜) :
    headDiag (E := E) (p := p) F (fun n => c * f n) = c • headDiag F f :=
  ContinuousLinearMap.ext fun x => ext_coeff <| funext fun n => by
    rw [coeff_headDiag, smul_apply, coeff_smul, Pi.smul_apply, coeff_headDiag,
      smul_eq_mul]
    split_ifs <;> simp [mul_assoc]

end HeadDiagonals

section HeadDiagonalNorms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : Finset M)

/-- `‖P_F‖ ≤ 1`. -/
theorem norm_headProj_le : ‖headProj (𝕜 := 𝕜) (E := E) (p := p) F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_headProj_apply_le F x

/-- **The norm of a head diagonal**: `‖f n‖ ≤ C` on the head and `0 ≤ C` give `‖Λ_F(f)‖ ≤ C`. -/
theorem norm_headDiag_le (f : M → 𝕜) {C : ℝ} (hC : ∀ n ∈ F, ‖f n‖ ≤ C) (hC0 : 0 ≤ C) :
    ‖headDiag (E := E) (p := p) F f‖ ≤ C :=
  norm_diagCLM_le _ _ (fun n => by
    by_cases hn : n ∈ F
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hn)]
      exact hC n hn
    · rw [Set.indicator_of_notMem (fun h => hn (Finset.mem_coe.1 h)), norm_zero]
      exact hC0) hC0

end HeadDiagonalNorms

end FourierDuffing.System

end
