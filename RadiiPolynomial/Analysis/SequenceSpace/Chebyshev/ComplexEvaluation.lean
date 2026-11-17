import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.AnchoredPrimitive
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Character
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Complex evaluation of the bilateral Chebyshev algebra on `[-1, 1]`

The carrier is the complex bilateral algebra `lpOneAlg ℤ (geomFiberZ ℂ μ)` (index `ℤ`, weight
`μ^|j|`, `1 ≤ μ`). An element `a` is read as the function `s ↦ ∑_(j ∈ ℤ) a_j T_|j|(s)` on
`[-1, 1]`; on this reading the anchored primitive `lpOneAlg.chebPrimitive μ` is the integral
`∫_(-1)^s`, and a reflection-fixed element (`a_(-j) = a_j`) is determined by its values on
`[-1, 1]`.

Contents.

* Scalar facts (namespace `RadiiPolynomial`). The circle character
  `circleChar φ : ℤ → ℂ`, `j ↦ e^(i j φ)`, with `circleChar_zero`, `circleChar_add`,
  `norm_circleChar`, `circleChar_add_neg` (`e^(ijφ) + e^(-ijφ) = 2 T_j(cos φ)`), the weight bound
  `norm_circleChar_le`, `circleChar_eq` and `tsum_mul_circleChar` (a series against the character
  is the realization `Fourier.realization`). The Chebyshev function
  `chebTComplex j s = (T_j(s) : ℂ)`, with `chebTComplex_zero`, `chebTComplex_neg`,
  `chebTComplex_cos`, `continuous_chebTComplex`, `norm_chebTComplex_le` (`|T_j(s)| ≤ 1` on
  `[-1, 1]`) and `norm_chebTComplex_le_weight`. The column polynomials of the primitive,
  `chebPrimitivePoly n = s(n+1) T_(n+1) − s(n−1) T_(n−1) + A(n)` (the column data of
  `Chebyshev/AnchoredPrimitive`), with `T_eval_neg_one_eq_chebPrimitiveSign`,
  `C_chebPrimitiveCoef_mul_derivative_T`, `derivative_chebPrimitivePoly` (`Q_n' = T_n`),
  `chebPrimitivePoly_eval_neg_one` (`Q_n(-1) = 0`), `hasDerivAt_chebPrimitivePoly` and
  `integral_chebTComplex` (`∫_(-1)^s T_n = Q_n(s)`).
* Carrier facts (namespace `RadiiPolynomial.lpOneAlg`, `1 ≤ μ`). `summable_mul_of_norm_le_one`,
  `toRealSeq_neg_of_symm`, `tsum_int_eq_of_symm` (over any `RCLike` field; folding the
  bilateral series of a reflection-fixed element). The evaluation at the angle `φ`,
  `circleEval μ φ`, a continuous algebra homomorphism to `ℂ` built as `charEval` at
  `circleChar φ`, with `circleEval_apply`. The evaluation
  `chebEval μ a s = ∑' j, a_j T_j(s)` and, for `s ∈ [-1, 1]`, the continuous linear functional
  `chebEvalAtCLM μ hs` (the lift of the columns `j ↦ T_j(s)` at constant `1`), with
  `chebEvalAtCLM_apply`, `chebEval_single`, `circleEval_eq_chebEval_cos` (on reflection-fixed
  elements `circleEval μ φ a = chebEval μ a (cos φ)`), `chebEvalAtCLM_chebPrimitiveCol`, and the
  primitive as an integral `chebEval_chebPrimitive`:
  `chebEval μ (chebPrimitive μ a) s = ∫_(-1)^s chebEval μ a v dv` for every `a` and `s ∈ [-1, 1]`.
* Separation: `eq_zero_of_chebEval_eq_zero` (a reflection-fixed element with `chebEval` zero on
  `[-1, 1]` is zero) and `eq_of_chebEval_eq`. The reflection hypothesis is needed:
  `e_1 − e_(-1)` is nonzero and its evaluation vanishes identically. The proof passes to the
  circle (`circleEval_eq_chebEval_cos`) and uses Fourier uniqueness
  `Fourier.eq_zero_of_realization_eq_zero`; this is the one import of `Fourier/Realization`.
* The power law at the unit value `chebPrimitive_pow` (`J (J 1 ^ n) = (n + 1)⁻¹ • J 1 ^ (n + 1)`).

Relation to the real evaluator of `Chebyshev/Evaluation`. `l1Chebyshev.eval a t =
a₀ + 2 ∑_(k ≥ 1) a_k T_k(t)` acts on the real carrier `l1Chebyshev ν = lpOneAlg ℤ (geomFiberZ ℝ ν)`,
with real values, and reads the modes `k ≥ 0` only; `evalAtCLM t ht` is its real functional, of
norm `≤ 2`. Here the carrier is the complex one, the values are complex, and `chebEval` reads all
modes, `∑_(j ∈ ℤ) a_j T_|j|(s)` (`T_(-j) = T_j`), so `chebEvalAtCLM` has norm `≤ 1`. On
reflection-fixed elements the two series have the same form `a₀ + 2 ∑_(k ≥ 1) a_k T_k`; the
carriers have different scalars, so no bridging lemma is stated. The character `circleEval μ φ`
is the character of the closed annulus correspondence (`Chebyshev/Annulus`) at the unit-circle
point `e^(iφ)`, i.e. `charEval` at `circleChar φ`.

Staged: consumed by the affine Taylor-to-Chebyshev family (its evaluation and primitive facts,
through the separation) and by the time slice of the product carrier (`chebTComplex`).
-/

noncomputable section

namespace RadiiPolynomial

open Set

/-! ### The circle character and the Chebyshev functions -/

section Scalar

/-- The circle character `j ↦ e^(i j φ)` of `ℤ`. -/
def circleChar (φ : ℝ) (j : ℤ) : ℂ := Complex.exp ((((j : ℝ) * φ : ℝ) : ℂ) * Complex.I)

/-- `e^(i 0 φ) = 1`. -/
theorem circleChar_zero (φ : ℝ) : circleChar φ 0 = 1 := by simp [circleChar]

/-- `e^(i (p + q) φ) = e^(i p φ) e^(i q φ)`. -/
theorem circleChar_add (φ : ℝ) (p q : ℤ) :
    circleChar φ (p + q) = circleChar φ p * circleChar φ q := by
  simp only [circleChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The circle character has modulus one. -/
theorem norm_circleChar (φ : ℝ) (j : ℤ) : ‖circleChar φ j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The Chebyshev function `s ↦ T_j(s)` as a complex number: Mathlib's
`Polynomial.Chebyshev.T ℝ j` evaluated at the real `s` and cast to `ℂ`. For `j : ℤ`,
`T_(-j) = T_j` (`chebTComplex_neg`), so this is `T_|j|(s)`. -/
def chebTComplex (j : ℤ) (s : ℝ) : ℂ := (((Polynomial.Chebyshev.T ℝ j).eval s : ℝ) : ℂ)

/-- `T_0 = 1`. -/
theorem chebTComplex_zero (s : ℝ) : chebTComplex 0 s = 1 := by simp [chebTComplex]

/-- `T_(-j) = T_j`. -/
theorem chebTComplex_neg (j : ℤ) (s : ℝ) : chebTComplex (-j) s = chebTComplex j s := by
  simp only [chebTComplex, Polynomial.Chebyshev.T_neg]

/-- `T_j(cos φ) = cos(j φ)` (Mathlib `Polynomial.Chebyshev.T_real_cos`). -/
theorem chebTComplex_cos (j : ℤ) (φ : ℝ) :
    chebTComplex j (Real.cos φ) = ((Real.cos (j * φ) : ℝ) : ℂ) := by
  rw [chebTComplex, Polynomial.Chebyshev.T_real_cos]

/-- `s ↦ T_j(s)` is continuous. -/
theorem continuous_chebTComplex (j : ℤ) : Continuous (chebTComplex j) :=
  Complex.continuous_ofReal.comp (Polynomial.continuous _)

/-- `|T_j(s)| ≤ 1` on `[-1, 1]`. -/
theorem norm_chebTComplex_le {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (j : ℤ) :
    ‖chebTComplex j s‖ ≤ 1 := by
  rw [chebTComplex, Complex.norm_real, Real.norm_eq_abs]
  exact Polynomial.Chebyshev.abs_eval_T_real_le_one j (abs_le.mpr hs)

/-- `e^(i j φ) + e^(-i j φ) = 2 T_j(cos φ)`. -/
theorem circleChar_add_neg (φ : ℝ) (j : ℤ) :
    circleChar φ j + circleChar φ (-j) = 2 * chebTComplex j (Real.cos φ) := by
  rw [chebTComplex_cos, Complex.ofReal_cos, Complex.two_cos, circleChar, circleChar]
  push_cast
  ring_nf

/-- The circle character written with `Complex.exp (k θ i)`. -/
theorem circleChar_eq (θ : ℝ) (k : ℤ) : circleChar θ k = Complex.exp (k * θ * Complex.I) := by
  simp only [circleChar, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- A series against the circle character is the realization `Fourier.realization`. -/
theorem tsum_mul_circleChar (f : ℤ → ℂ) (θ : ℝ) :
    ∑' k : ℤ, f k * circleChar θ k = Fourier.realization f θ :=
  tsum_congr fun k => by rw [circleChar_eq]

end Scalar

/-! ### The column polynomials of the primitive -/

section ColumnPolynomials

open Polynomial
open Polynomial.Chebyshev (T U)

/-- `T_k(-1) = (-1)^k`. -/
theorem T_eval_neg_one_eq_chebPrimitiveSign (k : ℤ) :
    (T ℝ k).eval (-1) = chebPrimitiveSign k := by
  rw [Polynomial.Chebyshev.T_eval_neg_one, chebPrimitiveSign, Int.cast_negOnePow]

/-- The anchored column polynomial `Q_n = s(n+1) T_(n+1) − s(n−1) T_(n−1) + A(n)` of the
primitive, with the column data `chebPrimitiveCoef` (`s`) and `chebPrimitiveAnchor` (`A`). -/
def chebPrimitivePoly (n : ℤ) : ℝ[X] :=
  C (chebPrimitiveCoef (n + 1)) * T ℝ (n + 1) - C (chebPrimitiveCoef (n - 1)) * T ℝ (n - 1)
    + C (chebPrimitiveAnchor n)

/-- `s(k) T_k' = U_(k-1)/2` for every `k : ℤ` (at `k = 0` both sides vanish, `U_(-1) = 0`). -/
theorem C_chebPrimitiveCoef_mul_derivative_T (k : ℤ) :
    C (chebPrimitiveCoef k) * derivative (T ℝ k) = C (1 / 2) * U ℝ (k - 1) := by
  rw [Polynomial.Chebyshev.T_derivative_eq_U]
  by_cases hk : k = 0
  · subst hk
    simp [Polynomial.Chebyshev.U_neg_one]
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [chebPrimitiveCoef_of_ne_zero hk, ← mul_assoc, ← map_intCast (C : ℝ →+* ℝ[X]) k, ← C_mul]
    congr 2
    rw [one_div, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hk', mul_one]

/-- `Q_n' = T_n` for every `n : ℤ`. -/
theorem derivative_chebPrimitivePoly (n : ℤ) : derivative (chebPrimitivePoly n) = T ℝ n := by
  rw [chebPrimitivePoly, derivative_add, derivative_sub, derivative_C, add_zero,
    derivative_C_mul, derivative_C_mul, C_chebPrimitiveCoef_mul_derivative_T,
    C_chebPrimitiveCoef_mul_derivative_T, add_sub_cancel_right, sub_sub, one_add_one_eq_two,
    Polynomial.Chebyshev.U_sub_two, Polynomial.Chebyshev.T_eq_U_sub_X_mul_U]
  have h2 : (C (1 / 2 : ℝ) : ℝ[X]) + C (1 / 2) = 1 := by
    rw [← C_add, ← C_1]
    norm_num
  linear_combination (U ℝ n - X * U ℝ (n - 1)) * h2

/-- The anchor: `Q_n(-1) = 0`. -/
theorem chebPrimitivePoly_eval_neg_one (n : ℤ) : (chebPrimitivePoly n).eval (-1) = 0 := by
  simp only [chebPrimitivePoly, eval_add, eval_sub, eval_mul, eval_C,
    T_eval_neg_one_eq_chebPrimitiveSign]
  rw [chebPrimitiveSign_add_one, chebPrimitiveSign_sub_one, chebPrimitiveAnchor]
  ring

/-- `v ↦ Q_n(v)`, cast to `ℂ`, has derivative `T_n(v)`. -/
theorem hasDerivAt_chebPrimitivePoly (n : ℤ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => (((chebPrimitivePoly n).eval v : ℝ) : ℂ)) (chebTComplex n v) v := by
  have h := (chebPrimitivePoly n).hasDerivAt v
  rw [derivative_chebPrimitivePoly] at h
  exact h.ofReal_comp

/-- `∫_(-1)^s T_n = Q_n(s)` for every `n : ℤ` and every real `s`. -/
theorem integral_chebTComplex (n : ℤ) (s : ℝ) :
    ∫ v in (-1 : ℝ)..s, chebTComplex n v = (((chebPrimitivePoly n).eval s : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_chebPrimitivePoly n v)
    ((continuous_chebTComplex n).intervalIntegrable _ _)]
  simp [chebPrimitivePoly_eval_neg_one]

end ColumnPolynomials

/-! ### Weight bounds of the evaluation columns -/

section WeightBounds

variable (μ : PosReal) [Fact (1 ≤ (μ : ℝ))]

/-- The circle character is bounded by the weight: `‖e^(i j φ)‖ ≤ μ^|j|` (`1 ≤ μ`). -/
theorem norm_circleChar_le (φ : ℝ) (j : ℤ) : ‖circleChar φ j‖ ≤ (μ : ℝ) ^ j.natAbs := by
  rw [norm_circleChar]
  exact one_le_pow₀ Fact.out

/-- On `[-1, 1]`, `‖T_j(s)‖ ≤ 1 · μ^|j|` (`1 ≤ μ`): the column bound of `chebEvalAtCLM`. -/
theorem norm_chebTComplex_le_weight {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (j : ℤ) :
    ‖chebTComplex j s‖ ≤ 1 * FiberTrivialization.weight (E := geomFiberZ ℂ μ) j := by
  rw [one_mul, geomFiberZ_weight]
  exact (norm_chebTComplex_le hs j).trans (one_le_pow₀ Fact.out)

end WeightBounds

namespace lpOneAlg

/-! ### Coefficient series on the complex bilateral carrier -/

section Carrier

variable (μ : PosReal) [Fact (1 ≤ (μ : ℝ))]

/-- `∑' j, a_j g_j` converges for a bounded family `‖g j‖ ≤ 1` (`1 ≤ μ`). -/
theorem summable_mul_of_norm_le_one {𝕜 : Type*} [RCLike 𝕜] (a : lpOneAlg ℤ (geomFiberZ 𝕜 μ))
    {g : ℤ → 𝕜} (hg : ∀ j, ‖g j‖ ≤ 1) : Summable fun j => a.toRealSeq j * g j :=
  (WeightedLp.Bilateral.summable_norm_toRealSeq μ a).of_norm_bounded fun j => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg j)

/-- Coefficients of a reflection-fixed element (`refl a = a`) are even. -/
theorem toRealSeq_neg_of_symm {𝕜 : Type*} [RCLike 𝕜] {a : lpOneAlg ℤ (geomFiberZ 𝕜 μ)}
    (ha : refl (geomFiberZ_weight_neg_le (𝕜 := 𝕜) μ) a = a) (j : ℤ) :
    a.toRealSeq (-j) = a.toRealSeq j := by
  conv_rhs => rw [← ha]
  rw [toRealSeq_refl]

/-- Folding the bilateral series of a reflection-fixed element:
`∑'_(j ∈ ℤ) a_j g_j = a_0 g_0 + ∑'_(n ∈ ℕ) a_(n+1) (g_(n+1) + g_(-(n+1)))`. -/
theorem tsum_int_eq_of_symm {𝕜 : Type*} [RCLike 𝕜] {a : lpOneAlg ℤ (geomFiberZ 𝕜 μ)}
    (ha : refl (geomFiberZ_weight_neg_le (𝕜 := 𝕜) μ) a = a) {g : ℤ → 𝕜}
    (hs : Summable fun j => a.toRealSeq j * g j) :
    ∑' j, a.toRealSeq j * g j = a.toRealSeq 0 * g 0
      + ∑' n : ℕ, a.toRealSeq ((n : ℤ) + 1) * (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))) := by
  have h := (hasSum_nat_add_iff' 1).mpr hs.hasSum.nat_add_neg
  have h2 : HasSum
      (fun n : ℕ => a.toRealSeq ((n : ℤ) + 1) * (g ((n : ℤ) + 1) + g (-((n : ℤ) + 1))))
      (∑' j, a.toRealSeq j * g j - a.toRealSeq 0 * g 0) := by
    convert h using 1
    · funext n
      simp only [Nat.cast_add, Nat.cast_one, toRealSeq_neg_of_symm μ ha]
      ring
    · simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero]
      ring
  rw [h2.tsum_eq]
  ring

/-! ### The evaluation at an angle -/

/-- **Evaluation at the angle `φ`**: the continuous algebra homomorphism
`lpOneAlg ℤ (geomFiberZ ℂ μ) →A[ℂ] ℂ`, `e_j ↦ e^(i j φ)`, built as `charEval` at the circle
character `circleChar φ` (`1 ≤ μ`). It is the bilateral unit lift `geomUnitLift`
(`Chebyshev/UnitLift`) at the unit `e^(iφ)` with constant `1`. -/
def circleEval (φ : ℝ) : lpOneAlg ℤ (geomFiberZ ℂ μ) →A[ℂ] ℂ :=
  charEval (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (circleChar φ) (circleChar_zero φ)
    (circleChar_add φ) (norm_circleChar_le μ φ)

/-- Series form: `circleEval μ φ a = ∑' j, a_j e^(i j φ)`. -/
theorem circleEval_apply (φ : ℝ) (a : lpOneAlg ℤ (geomFiberZ ℂ μ)) :
    circleEval μ φ a = ∑' j, a.toRealSeq j * circleChar φ j := rfl

/-! ### The evaluation on `[-1, 1]` -/

/-- **The bilateral Chebyshev evaluation** `chebEval μ a s = ∑' j, a_j T_j(s)`
(`T_(-j) = T_j`, so this is `∑_(j ∈ ℤ) a_j T_|j|(s)`). -/
def chebEval (a : lpOneAlg ℤ (geomFiberZ ℂ μ)) (s : ℝ) : ℂ :=
  ∑' j, a.toRealSeq j * chebTComplex j s

/-- For `s ∈ [-1, 1]`, the evaluation at `s` as a continuous linear functional of norm `≤ 1`:
the lift of the columns `j ↦ T_j(s)` at constant `1` (`1 ≤ μ`). -/
def chebEvalAtCLM {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : lpOneAlg ℤ (geomFiberZ ℂ μ) →L[ℂ] ℂ :=
  liftCLM (fun j => chebTComplex j s) 1 (norm_chebTComplex_le_weight μ hs)

/-- `chebEvalAtCLM μ hs a = chebEval μ a s`. -/
theorem chebEvalAtCLM_apply {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (a : lpOneAlg ℤ (geomFiberZ ℂ μ)) :
    chebEvalAtCLM μ hs a = chebEval μ a s := by
  simp only [chebEvalAtCLM, liftCLM_apply, smul_eq_mul]
  rfl

omit [Fact (1 ≤ (μ : ℝ))] in
/-- Atom evaluation: `chebEval μ e_j s = T_j(s)` for every `μ` and every real `s`. -/
theorem chebEval_single (s : ℝ) (j : ℤ) : chebEval μ (single j 1) s = chebTComplex j s := by
  rw [chebEval, tsum_eq_single j fun k hk => by rw [toRealSeq_single, ite_eq_right hk, zero_mul],
    toRealSeq_single, ite_eq_left rfl, one_mul]

/-- On reflection-fixed elements, `circleEval μ φ a = chebEval μ a (cos φ)`. -/
theorem circleEval_eq_chebEval_cos {a : lpOneAlg ℤ (geomFiberZ ℂ μ)}
    (ha : refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) a = a) (φ : ℝ) :
    circleEval μ φ a = chebEval μ a (Real.cos φ) := by
  have hc : Real.cos φ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  rw [circleEval_apply, chebEval,
    tsum_int_eq_of_symm μ ha
      (summable_mul_of_norm_le_one μ a fun j => (norm_circleChar φ j).le),
    tsum_int_eq_of_symm μ ha (summable_mul_of_norm_le_one μ a (norm_chebTComplex_le hc))]
  congr 1
  · rw [circleChar_zero, chebTComplex_zero]
  · refine tsum_congr fun n => ?_
    rw [circleChar_add_neg, chebTComplex_neg, ← two_mul]

/-! ### The primitive as an integral -/

/-- The evaluation of column `n` of the primitive is the column polynomial:
`chebEvalAtCLM μ hs (chebPrimitiveCol μ n) = Q_n(s)`. -/
theorem chebEvalAtCLM_chebPrimitiveCol {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (n : ℤ) :
    chebEvalAtCLM μ hs (chebPrimitiveCol μ n) = (((chebPrimitivePoly n).eval s : ℝ) : ℂ) := by
  rw [chebPrimitiveCol, single_smul (n + 1), single_smul (n - 1), single_smul (0 : ℤ)]
  simp only [chebEvalAtCLM, map_add, map_sub, map_smul, liftCLM_single, smul_eq_mul,
    chebPrimitivePoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, chebTComplex, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
    RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

/-- **The primitive as an integral.**
`chebEval μ (chebPrimitive μ a) s = ∫_(-1)^s chebEval μ a v dv`
for every `a` and every `s ∈ [-1, 1]` (`1 ≤ μ`; termwise integration by dominated convergence
with the summable bound `‖a_j‖`). -/
theorem chebEval_chebPrimitive (a : lpOneAlg ℤ (geomFiberZ ℂ μ)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    chebEval μ (chebPrimitive μ a) s = ∫ v in (-1 : ℝ)..s, chebEval μ a v := by
  have hL : HasSum (fun n => a.toRealSeq n * (((chebPrimitivePoly n).eval s : ℝ) : ℂ))
      (chebEval μ (chebPrimitive μ a) s) := by
    rw [← chebEvalAtCLM_apply μ hs, chebPrimitive, liftCLM_apply]
    have := (liftCLM_summable _ (norm_chebPrimitiveCol_le μ) a).hasSum.mapL
      (chebEvalAtCLM μ hs)
    convert this using 1
    funext n
    rw [map_smul, chebEvalAtCLM_chebPrimitiveCol, smul_eq_mul]
  have hR : HasSum (fun n => ∫ v in (-1 : ℝ)..s, a.toRealSeq n * chebTComplex n v)
      (∫ v in (-1 : ℝ)..s, chebEval μ a v) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖a.toRealSeq n‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (continuous_const.mul (continuous_chebTComplex n)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun v hv => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_chebTComplex_le
          ((uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.2 (by norm_num)) hs)) hv) n)
    · exact Filter.Eventually.of_forall fun v _ => WeightedLp.Bilateral.summable_norm_toRealSeq μ a
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun v hv => ?_
      exact (summable_mul_of_norm_le_one μ a (norm_chebTComplex_le
        ((uIoc_subset_uIcc.trans (uIcc_subset_Icc (left_mem_Icc.2 (by norm_num)) hs)) hv))).hasSum
  refine hL.unique ?_
  convert hR using 1
  funext n
  rw [intervalIntegral.integral_const_mul, integral_chebTComplex]

/-! ### Separation of reflection-fixed elements on `[-1, 1]` -/

/-- **Separation.** A reflection-fixed element of the complex bilateral carrier whose evaluation
`chebEval` vanishes on `[-1, 1]` is zero (`1 ≤ μ`). -/
theorem eq_zero_of_chebEval_eq_zero {a : lpOneAlg ℤ (geomFiberZ ℂ μ)}
    (ha : refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) a = a)
    (h0 : ∀ ξ ∈ Icc (-1 : ℝ) 1, chebEval μ a ξ = 0) : a = 0 := by
  have hR : Fourier.realization (toRealSeq a) = 0 := funext fun θ => by
    rw [← tsum_mul_circleChar, ← circleEval_apply μ θ a, circleEval_eq_chebEval_cos μ ha θ,
      Pi.zero_apply]
    exact h0 _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  exact ext_toRealSeq
    ((Fourier.eq_zero_of_realization_eq_zero (WeightedLp.Bilateral.summable_norm_toRealSeq μ a)
      hR).trans toRealSeq_zero.symm)

/-- Two reflection-fixed elements with equal `chebEval` on `[-1, 1]` are equal. -/
theorem eq_of_chebEval_eq {a b : lpOneAlg ℤ (geomFiberZ ℂ μ)}
    (ha : refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) a = a)
    (hb : refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ) b = b)
    (h : ∀ ξ ∈ Icc (-1 : ℝ) 1, chebEval μ a ξ = chebEval μ b ξ) : a = b := by
  refine sub_eq_zero.mp (eq_zero_of_chebEval_eq_zero μ (by rw [map_sub, ha, hb]) fun ξ hξ => ?_)
  rw [← chebEvalAtCLM_apply μ hξ, map_sub, chebEvalAtCLM_apply, chebEvalAtCLM_apply, h ξ hξ,
    sub_self]

/-! ### The power law of the primitive at its unit value -/

omit [Fact (1 ≤ (μ : ℝ))] in
/-- `chebEval μ 1 s = 1`. -/
private theorem chebEval_one (s : ℝ) : chebEval μ (1 : lpOneAlg ℤ (geomFiberZ ℂ μ)) s = 1 := by
  rw [one_eq_single_zero, chebEval_single, chebTComplex_zero]

/-- `chebEval μ ((chebPrimitive μ 1)ⁿ) s = (1 + s)ⁿ` on `[-1, 1]` (the primitive as an integral,
then the angle evaluation, an algebra homomorphism, on the reflection-fixed `chebPrimitive μ 1`). -/
private theorem chebEval_chebPrimitive_one_pow (n : ℕ) {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    chebEval μ (chebPrimitive μ (1 : lpOneAlg ℤ (geomFiberZ ℂ μ)) ^ n) ξ
      = ((1 + ξ : ℝ) : ℂ) ^ n := by
  have hr : refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ)
      (chebPrimitive μ (1 : lpOneAlg ℤ (geomFiberZ ℂ μ))) = chebPrimitive μ 1 :=
    chebPrimitive_symm μ (map_one _)
  have h1 : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 →
      chebEval μ (chebPrimitive μ (1 : lpOneAlg ℤ (geomFiberZ ℂ μ))) v = ((1 + v : ℝ) : ℂ) :=
    fun hv => by
      rw [chebEval_chebPrimitive μ _ hv]
      simp only [chebEval_one μ]
      rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
      push_cast; ring
  obtain ⟨φ, rfl⟩ : ∃ φ, Real.cos φ = ξ := ⟨Real.arccos ξ, Real.cos_arccos hξ.1 hξ.2⟩
  rw [← circleEval_eq_chebEval_cos μ (by rw [map_pow, hr]), map_pow,
    circleEval_eq_chebEval_cos μ hr, h1 hξ]

/-- **Power law at the unit value**: `J (J 1 ^ n) = (n + 1)⁻¹ • J 1 ^ (n + 1)` for
`J = chebPrimitive μ` (the primitive as an integral and the separation of reflection-fixed
elements; `J 1` evaluates to `s ↦ 1 + s`). The target power-law hypothesis of
`AnchoredPrimitive.smul_comp_eq_of_map_apply_one_eq`. -/
theorem chebPrimitive_pow (n : ℕ) :
    chebPrimitive (𝕜 := ℂ) μ (chebPrimitive μ 1 ^ n)
      = ((n : ℂ) + 1)⁻¹ • chebPrimitive (𝕜 := ℂ) μ 1 ^ (n + 1) := by
  have hr : ∀ k : ℕ, refl (geomFiberZ_weight_neg_le (𝕜 := ℂ) μ)
      (chebPrimitive μ (1 : lpOneAlg ℤ (geomFiberZ ℂ μ)) ^ k) = chebPrimitive μ 1 ^ k :=
    fun k => by rw [map_pow, chebPrimitive_symm μ (map_one _)]
  refine eq_of_chebEval_eq μ (chebPrimitive_symm μ (hr n)) (by rw [map_smul, hr]) fun ξ hξ => ?_
  have hF : ∀ v : ℝ, HasDerivAt
      (fun v : ℝ => ((n : ℂ) + 1)⁻¹ * (((1 + v : ℝ)) : ℂ) ^ (n + 1))
      ((((1 + v : ℝ)) : ℂ) ^ n) v := fun v => by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 v := (hasDerivAt_id v).const_add 1
    have h2 := (h1.ofReal_comp.pow (n + 1)).const_mul ((n : ℂ) + 1)⁻¹
    convert h2 using 1
    rw [Nat.add_sub_cancel]
    have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun v : ℝ => (((1 + v : ℝ)) : ℂ) ^ n)
      MeasureTheory.volume (-1) ξ :=
    (by fun_prop : Continuous fun v : ℝ => (((1 + v : ℝ)) : ℂ) ^ n).intervalIntegrable _ _
  have hL : chebEval μ (chebPrimitive μ (chebPrimitive μ 1 ^ n)) ξ
      = ((n : ℂ) + 1)⁻¹ * (((1 + ξ : ℝ)) : ℂ) ^ (n + 1) := by
    rw [chebEval_chebPrimitive μ _ hξ]
    refine (intervalIntegral.integral_congr (g := fun v : ℝ => (((1 + v : ℝ)) : ℂ) ^ n)
      fun v hv => chebEval_chebPrimitive_one_pow μ n
        (uIcc_subset_Icc (left_mem_Icc.2 (by norm_num)) hξ hv)).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hF v) hint]
    simp
  have hR : chebEval μ (((n : ℂ) + 1)⁻¹ • chebPrimitive μ 1 ^ (n + 1)) ξ
      = ((n : ℂ) + 1)⁻¹ * (((1 + ξ : ℝ)) : ℂ) ^ (n + 1) := by
    rw [← chebEvalAtCLM_apply μ hξ, map_smul, chebEvalAtCLM_apply,
      chebEval_chebPrimitive_one_pow μ (n + 1) hξ, smul_eq_mul]
  rw [hL, hR]

end Carrier

end lpOneAlg

end RadiiPolynomial
