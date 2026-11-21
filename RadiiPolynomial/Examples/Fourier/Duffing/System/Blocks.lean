import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.HeadProj

/-!
# Book §10.1 Helmholtz–Duffing as a first-order system: head diagonals

Small operator facts on head diagonals used by the system certificate of this folder, stated for
any frame; nothing here is specific to the Duffing data. On `X = WeightedLp M E p` with a finite
head `F`, the head diagonal `Λ_F(f) = diag(1_F f)` of a constant is a multiple of `P_F`
(`headDiag_const`), a scalar factor of the symbol leaves the operator (`headDiag_const_mul`),
`‖Λ_F(f)‖ ≤ C` when `‖f n‖ ≤ C` on `F` (`norm_headDiag_le`), and `‖P_F‖ ≤ 1`
(`norm_headProj_le`). The block operators on a finite product are `WeightedLp.Pi.blockOp`
(`Operators/ProductHead.lean`).
-/

open scoped ENNReal NNReal

noncomputable section

namespace FourierDuffing.System

open RadiiPolynomial RadiiPolynomial.WeightedLp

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
