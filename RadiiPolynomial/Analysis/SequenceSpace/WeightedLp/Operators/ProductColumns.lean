import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.FiniteBlock
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.LiftBound

/-!
# Columns bound an operator on a finite product of weighted ℓ¹ spaces

Let `X = WeightedLp M E 1` be framed over `𝕜` with weight `ω`, let `ι` be a finite type of
input components, so that `ι → X` carries the maximum norm, and let `∀ i : κ, Y i` be a finite
product of normed spaces. The columns of a bounded operator `B : (ι → X) →L[𝕜] ∀ i, Y i` are the
images `B (Pi.single j (single k 1))` of the scalar atoms of every input component.

## The column bound

If the column `(j, k)` has norm at most `b i j * ω k` in every output component `i`, and every row
sum of `b` is at most `C` with `0 ≤ C`, then `‖B‖ ≤ C` (`Pi.opNorm_le_of_columns`). The proof
reads each block `proj i ∘ B ∘ single j` through the column principle on one ℓ¹ component
(`WeightedLp.opNorm_le_iff_liftBound`, `WeightedLp.liftBound_one_iff`), then sums the blocks of
one row. No entry of `b` is assumed nonnegative and no component is assumed nonempty: a column
bound at one mode forces `0 ≤ b i j`, and without modes the carrier is zero.

The supremum over the output components sits outside the sum over the input components: the bound
is the maximum row sum of the matrix `b` of column constants, not a maximum over modes of the row
sums of modal matrices (the latter is not an upper bound for `‖B‖` in general).

## The norm in coefficients and the mass of a column

Every element of `X` has the norm `‖x‖ = ∑' n, ‖coeff x n‖ ω n` (`WeightedLp.norm_eq_tsum_coeff`).
An element whose coordinates follow a rule `c` vanishing off a finite set `s` has the norm
`‖y‖ = ∑ n ∈ s, ‖c n‖ ω n` (`WeightedLp.norm_eq_sum_of_coeff_eq`), the same identity on the
support of `c`.
-/

namespace RadiiPolynomial.WeightedLp

section Mass

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]

/-- **The norm of `ℓ¹` in the frame**: `‖x‖₁ = ∑' n, ‖coeff x n‖ ω n` for every
`x : WeightedLp M E 1` (`lp.norm_eq_tsum_rpow` at `p = 1` and `norm_apply_eq`). -/
theorem norm_eq_tsum_coeff (x : WeightedLp M E 1) :
    ‖x‖ = ∑' n, ‖coeff x n‖ * FiberTrivialization.weight (E := E) n := by
  rw [lp.norm_eq_tsum_rpow (by simp) x]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  exact tsum_congr fun n => norm_apply_eq x n

/-- **The mass of an exact coefficient rule**: if `coeff y n = c n` for every mode and `c`
vanishes off the finite set `s`, then `‖y‖₁ = ∑ n ∈ s, ‖c n‖ ω n`. -/
theorem norm_eq_sum_of_coeff_eq (y : WeightedLp M E 1) (s : Finset M) (c : M → 𝕜)
    (hy : ∀ n, coeff y n = c n) (hs : ∀ n ∉ s, c n = 0) :
    ‖y‖ = ∑ n ∈ s, ‖c n‖ * FiberTrivialization.weight (E := E) n := by
  rw [norm_eq_tsum_coeff, tsum_eq_sum fun n hn => by rw [hy, hs n hn, norm_zero, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => by rw [hy]

end Mass

namespace Pi

section Columns

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [DecidableEq M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] {Y : κ → Type*}
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

/-- **The column bound on a product of ℓ¹ spaces**: if every column of `B` satisfies
`‖B (Pi.single j (single k 1)) i‖ ≤ b i j * ω k` and every row sum `∑ j, b i j` is at most
`C ≥ 0`, then `‖B‖ ≤ C` in the maximum norms. -/
theorem opNorm_le_of_columns (B : (ι → WeightedLp M E 1) →L[𝕜] (∀ i : κ, Y i))
    {b : κ → ι → ℝ} {C : ℝ}
    (hcol : ∀ i j k, ‖B (Pi.single j (single k 1)) i‖ ≤
      b i j * FiberTrivialization.weight (E := E) k)
    (hC : ∀ i, ∑ j, b i j ≤ C) (hC0 : 0 ≤ C) : ‖B‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  rcases isEmpty_or_nonempty M with hM | ⟨⟨k₀⟩⟩
  · -- Without modes every input is zero.
    have hx : x = 0 := funext fun j => ext_coeff (funext fun m => hM.elim m)
    rw [hx, map_zero, norm_zero]
    exact mul_nonneg hC0 (norm_nonneg _)
  · -- One mode forces every column constant to be nonnegative.
    have hb0 : ∀ i j, 0 ≤ b i j := fun i j =>
      (mul_nonneg_iff_of_pos_right (FiberTrivialization.weight_pos (E := E) k₀)).1
        ((norm_nonneg _).trans (hcol i j k₀))
    -- The block `proj i ∘ B ∘ single j` has norm at most `b i j`.
    have hblock : ∀ i j, ‖(ContinuousLinearMap.proj i).comp
        (B.comp (ContinuousLinearMap.single 𝕜 (fun _ : ι => WeightedLp M E 1) j))‖ ≤ b i j :=
      fun i j => (opNorm_le_iff_liftBound ENNReal.one_ne_top _ (hb0 i j)).2
        (liftBound_one_iff.2 ⟨hb0 i j, fun k => hcol i j k⟩)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg x))).2 fun i => ?_
    have hsum : B x i = ∑ j, (ContinuousLinearMap.proj i).comp
        (B.comp (ContinuousLinearMap.single 𝕜 (fun _ : ι => WeightedLp M E 1) j)) (x j) := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
      rfl
    rw [hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hblock i j) (norm_le_pi_norm x j)
        (norm_nonneg _) (hb0 i j)))).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg x)

end Columns

end Pi

end RadiiPolynomial.WeightedLp
