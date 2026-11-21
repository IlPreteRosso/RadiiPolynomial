import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Convolution
import RadiiPolynomial.Analysis.Norm.FibreSum
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# The `d`-fold convolution with a multiplier on `WeightedLp M E p`

On an additive commutative monoid `M` with a chosen frame `[FiberTrivialization 𝕜 M E]` of
derived weight `w = FiberTrivialization.weight`, the *fibre* of `n` at arity `d` is
`{k : Fin d → M // ∑ i, k i = n}` and the *fibre ratio* is `ρ_n(k) = w n / ∏ i, w (k i)`
(`fibreRatio`). For a carrier exponent `1 ≤ p ≤ ∞` with Hölder conjugate `q`, a *fibre bound*
`FibreBound w d q S` asks every `ρ_n` to lie in `ℓ^q` of its fibre with norm at most `S n`. A
multiplier `τ : M → 𝕜` with `‖τ n‖ S n ≤ B` then gives the bounded `d`-linear map
`multiConv h τ hB : X [×d]→L[𝕜] X`, `X = WeightedLp M E p`, with

* the coefficient computation
  `coeff (multiConv h τ hB x) n = τ n * ∑' k, ∏ i, coeff (x i) (k i)` (`coeff_multiConv`) and
  absolutely convergent fibre series (`summable_fibre_norm_prod_coeff`);
* the estimate on one fibre `w n ‖∑' k, ∏ i, coeff (x i) (k i)‖ ≤ ‖ρ_n‖_q ‖fibreProd x n‖_p`
  (`mul_norm_tsum_prod_coeff_le`), where `fibreProd x n k = ∏ i, ‖x i (k i)‖`;
* the bounds `‖multiConv h τ hB x‖ ≤ B ∏ i, ‖x i‖` (`norm_multiConv_apply_le`) and
  `‖multiConv h τ hB‖ ≤ B` (`opNorm_multiConv_le`), one statement for every `1 ≤ p ≤ ∞`.

At `p = 2` and an index that is an abelian group, the bound `‖multiConv h τ hB‖ ≤ B` is, by the
duality of `ℓ²`, the bound of the `(d + 1)`-linear form with multiplier `τ n w n / ∏ i, w (k i)`
on the hyperplane `k 0 + ⋯ + k (d - 1) - n = 0` by the supremum over the output variable `n` of
the `ℓ²` norm of the multiplier on the fibre of `n`: Lemma 3.9 of T. Tao, *Multilinear weighted
convolution of L² functions, and applications to nonlinear dispersive equations*, Amer. J. Math.
123 (2001), with the output variable held fixed.

The membership of the ratio in `ℓ^q` is a property of the weight alone, kept apart from the
estimate `‖τ n‖ S n ≤ B` with the multiplier: the fibre bound carries no scalar field, so a
change of multiplier changes only the scalar estimate.

At arity `0` the fibre of `n` is the empty tuple when `n = 0` and empty otherwise, and
`multiConv h τ hB` is the constant `τ 0 · single 0 1`.

## Proof

One Hölder step on each fibre (`lp.holderL` with exponents `(q, p)` and target `1`, applied to
`ρ_n` and `fibreProd x n`, through the identity
`ρ_n(k) ∏ i, ‖x i (k i)‖ = w n ‖∏ i, coeff (x i) (k i)‖`), then one aggregation step: the fibre
products lie in `ℓ^p(M)` with norm at most `∏ i, ‖x i‖`. For `p < ∞` the `p`-th powers of the
tuple products `k ↦ ∏ i, ‖x i (k i)‖` on `Fin d → M` have sum `∏ i, ‖x i‖ ^ p`, and the fibres
partition `Fin d → M`; for `p = ∞` every tuple product is at most `∏ i, ‖x i‖`. At `p = 1`,
`q = ∞` the Hölder step is the supremum bound of the ratio. Neither density of finitely supported
elements nor associativity is used. Scalar convergence of the fibre series, and hence
multilinearity, uses a complete scalar field; the estimates do not.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.WeightedLp

/-! ### The fibre ratio and the fibre bound -/

section Ratio

variable {M : Type*} [AddCommMonoid M]

/-- The fibre ratio at `n`: `ρ_n(k) = w n / ∏ i, w (k i)` on the fibre
`{k : Fin d → M // ∑ i, k i = n}` of the sum map. -/
def fibreRatio (w : M → ℝ) (d : ℕ) (n : M) (k : {k : Fin d → M // ∑ i, k i = n}) : ℝ :=
  w n / ∏ i, w (k.1 i)

/-- The fibre bound with profile `S`: every fibre ratio `ρ_n` lies in `ℓ^q` of its fibre, with
norm at most `S n`. -/
structure FibreBound (w : M → ℝ) (d : ℕ) (q : ℝ≥0∞) (S : M → ℝ) : Prop where
  mem : ∀ n, Memℓp (fibreRatio w d n) q
  le : ∀ n, ‖(⟨fibreRatio w d n, mem n⟩ :
    lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) q)‖ ≤ S n

variable {w : M → ℝ} {d : ℕ} {q : ℝ≥0∞} {S : M → ℝ}

/-- The profile of a fibre bound is nonnegative. -/
theorem FibreBound.nonneg (h : FibreBound w d q S) (n : M) : 0 ≤ S n :=
  (lp.norm_nonneg' _).trans (h.le n)

end Ratio

/-! ### The fibre products and their aggregation (frame-free) -/

section Aggregation

variable {M : Type*} [AddCommMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
  {p : ℝ≥0∞} {d : ℕ}

/-- The fibre product `k ↦ ∏ i, ‖x i (k i)‖` on the fibre of `n`. -/
def fibreProd (x : Fin d → WeightedLp M E p) (n : M) (k : {k : Fin d → M // ∑ i, k i = n}) :
    ℝ :=
  ∏ i, ‖x i (k.1 i)‖

private theorem fibreProd_nonneg (x : Fin d → WeightedLp M E p) (n : M)
    (k : {k : Fin d → M // ∑ i, k i = n}) : 0 ≤ fibreProd x n k :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

private theorem norm_fibreProd_rpow (x : Fin d → WeightedLp M E p) (n : M)
    (k : {k : Fin d → M // ∑ i, k i = n}) (r : ℝ) :
    ‖fibreProd x n k‖ ^ r = ∏ i, ‖x i (k.1 i)‖ ^ r := by
  rw [Real.norm_of_nonneg (fibreProd_nonneg x n k), fibreProd,
    Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]

omit [AddCommMonoid M] in
/-- The `p`-th powers of the tuple products `k ↦ ∏ i, ‖x i (k i)‖` on `Fin d → M` have sum
`∏ i, ‖x i‖ ^ p`. -/
private theorem hasSum_prod_rpow (hp : 0 < p.toReal) (x : Fin d → WeightedLp M E p) :
    HasSum (fun k : Fin d → M => ∏ i, ‖x i (k i)‖ ^ p.toReal) (∏ i, ‖x i‖ ^ p.toReal) :=
  NormHelpers.hasSum_pi_prod (f := fun i a => ‖x i a‖ ^ p.toReal) (fun _ _ => by positivity)
    fun i => lp.hasSum_norm hp (x i)

variable [Fact (1 ≤ p)]

private theorem fibreProd_le (x : Fin d → WeightedLp M E p) (n : M)
    (k : {k : Fin d → M // ∑ i, k i = n}) : ‖fibreProd x n k‖ ≤ ∏ i, ‖x i‖ := by
  rw [Real.norm_of_nonneg (fibreProd_nonneg x n k)]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_apply_le_norm (x i) _

/-- The fibre product lies in `ℓ^p` of the fibre. -/
theorem memℓp_fibreProd (x : Fin d → WeightedLp M E p) (n : M) : Memℓp (fibreProd x n) p := by
  rcases p.dichotomy with rfl | hp
  · exact memℓp_infty_iff.2 ⟨_, by rintro _ ⟨k, rfl⟩; exact fibreProd_le x n k⟩
  · exact memℓp_gen <| ((hasSum_prod_rpow (zero_lt_one.trans_le hp) x).summable.subtype _).congr
      fun k => (norm_fibreProd_rpow x n k _).symm

/-- **Aggregation**: `n ↦ ‖fibreProd x n‖_p` lies in `ℓ^p(M)` with norm at most `∏ i, ‖x i‖`. -/
private theorem fibreProd_norm (x : Fin d → WeightedLp M E p) :
    ∃ h : Memℓp (fun n => ‖(⟨fibreProd x n, memℓp_fibreProd x n⟩ :
      lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) p)‖) p,
      ‖(⟨_, h⟩ : lp (fun _ : M => ℝ) p)‖ ≤ ∏ i, ‖x i‖ := by
  have hX : 0 ≤ ∏ i, ‖x i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rcases p.dichotomy with rfl | hp
  · have hle (n : M) : ‖(⟨fibreProd x n, memℓp_fibreProd x n⟩ :
        lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) ∞)‖ ≤ ∏ i, ‖x i‖ :=
      lp.norm_le_of_forall_le hX fun k => fibreProd_le x n k
    exact ⟨memℓp_infty_iff.2 ⟨_, by
      rintro _ ⟨n, rfl⟩
      exact (Real.norm_of_nonneg (lp.norm_nonneg' _)).le.trans (hle n)⟩,
      lp.norm_le_of_forall_le hX fun n => (Real.norm_of_nonneg (lp.norm_nonneg' _)).le.trans (hle n)⟩
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have hrow (n : M) : ‖‖(⟨fibreProd x n, memℓp_fibreProd x n⟩ :
        lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) p)‖‖ ^ p.toReal =
          ∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, ‖x i (k.1 i)‖ ^ p.toReal := by
      rw [norm_norm, lp.norm_rpow_eq_tsum hp0]
      exact tsum_congr fun k => norm_fibreProd_rpow x n k _
    have hfib : HasSum (fun n : M => ∑' k : {k : Fin d → M // ∑ i, k i = n},
        ∏ i, ‖x i (k.1 i)‖ ^ p.toReal) (∏ i, ‖x i‖ ^ p.toReal) :=
      (hasSum_prod_rpow hp0 x).tsum_fiberwise fun k => ∑ i, k i
    refine ⟨memℓp_gen (hfib.summable.congr fun n => (hrow n).symm),
      lp.norm_le_of_tsum_le hp0 hX ((tsum_congr hrow).trans_le ?_)⟩
    rw [hfib.tsum_eq, Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]

end Aggregation

/-! ### The estimate on one fibre and on the output -/

section Estimate

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddCommMonoid M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} {d : ℕ}

/-- The pointwise identity `ρ_n(k) ∏ i, ‖x i (k i)‖ = w n ‖∏ i, coeff (x i) (k i)‖`. -/
private theorem fibreRatio_mul_fibreProd (x : Fin d → WeightedLp M E p) (n : M)
    (k : {k : Fin d → M // ∑ i, k i = n}) :
    fibreRatio (FiberTrivialization.weight (E := E)) d n k * fibreProd x n k =
      FiberTrivialization.weight (E := E) n * ‖∏ i, coeff (x i) (k.1 i)‖ := by
  have hk : ∏ i, FiberTrivialization.weight (E := E) (k.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => FiberTrivialization.weight_ne_zero _
  simp only [fibreRatio, fibreProd, norm_apply_eq, Finset.prod_mul_distrib, norm_prod]
  field_simp

/-- The multiplication family of the Hölder step on a fibre. -/
private def mulFamily {ι : Type*} : ι → ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  fun _ => ContinuousLinearMap.mul ℝ ℝ

private theorem norm_mulFamily_le {ι : Type*} (i : ι) :
    ‖mulFamily i‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  rw [NNReal.coe_one]; exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ

variable [Fact (1 ≤ p)] {q : ℝ≥0∞} [p.HolderConjugate q]

/-- Hölder's inequality on the fibre of `n`, before the triangle inequality. -/
private theorem fibre_holder {n : M}
    (hr : Memℓp (fibreRatio (FiberTrivialization.weight (E := E)) d n) q)
    (x : Fin d → WeightedLp M E p) :
    (Summable fun k : {k : Fin d → M // ∑ i, k i = n} => ‖∏ i, coeff (x i) (k.1 i)‖) ∧
      FiberTrivialization.weight (E := E) n *
          ∑' k : {k : Fin d → M // ∑ i, k i = n}, ‖∏ i, coeff (x i) (k.1 i)‖ ≤
        ‖(⟨_, hr⟩ : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) q)‖ *
          ‖(⟨_, memℓp_fibreProd x n⟩ : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) p)‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let H : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) 1 :=
    lp.holderL (p := q) (q := p) 1 mulFamily norm_mulFamily_le ⟨_, hr⟩ ⟨_, memℓp_fibreProd x n⟩
  have hH (k : {k : Fin d → M // ∑ i, k i = n}) :
      H k = FiberTrivialization.weight (E := E) n * ‖∏ i, coeff (x i) (k.1 i)‖ :=
    fibreRatio_mul_fibreProd x n k
  have hHnn (k : {k : Fin d → M // ∑ i, k i = n}) : ‖H k‖ = H k := Real.norm_of_nonneg <| by
    rw [hH]; exact mul_nonneg (FiberTrivialization.weight_nonneg n) (norm_nonneg _)
  have hHsum : Summable fun k => ‖H k‖ := by simpa using (lp.memℓp H).summable (by simp)
  have hHnorm : ‖H‖ = ∑' k, ‖H k‖ := by simpa using lp.norm_eq_tsum_rpow (by simp) H
  have hHle : ‖H‖ ≤ ‖(⟨_, hr⟩ : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) q)‖ *
      ‖(⟨_, memℓp_fibreProd x n⟩ : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) p)‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (lp.norm_nonneg' _)
        ((lp.norm_holderL_le 1 mulFamily norm_mulFamily_le).trans (by simp)))
      (lp.norm_nonneg' _))
  refine ⟨(hHsum.mul_left (FiberTrivialization.weight (E := E) n)⁻¹).congr fun k => by
    rw [hHnn, hH, ← mul_assoc, inv_mul_cancel₀ (FiberTrivialization.weight_ne_zero n), one_mul],
    ?_⟩
  rw [← tsum_mul_left]
  refine (tsum_congr fun k => ?_).trans_le (hHnorm ▸ hHle)
  rw [hHnn, hH]

/-- **Absolute convergence on one fibre**: if the fibre ratio of `n` lies in `ℓ^q`, the family
`k ↦ ∏ i, coeff (x i) (k i)` is absolutely summable on the fibre of `n`. -/
theorem summable_fibre_norm_prod_coeff {n : M}
    (hr : Memℓp (fibreRatio (FiberTrivialization.weight (E := E)) d n) q)
    (x : Fin d → WeightedLp M E p) :
    Summable fun k : {k : Fin d → M // ∑ i, k i = n} => ‖∏ i, coeff (x i) (k.1 i)‖ :=
  (fibre_holder hr x).1

/-- **The estimate on one fibre** (Hölder): if the fibre ratio `ρ_n` lies in `ℓ^q`, then
`w n ‖∑' k, ∏ i, coeff (x i) (k i)‖ ≤ ‖ρ_n‖_q ‖fibreProd x n‖_p`. -/
theorem mul_norm_tsum_prod_coeff_le {n : M}
    (hr : Memℓp (fibreRatio (FiberTrivialization.weight (E := E)) d n) q)
    (x : Fin d → WeightedLp M E p) :
    FiberTrivialization.weight (E := E) n *
        ‖∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, coeff (x i) (k.1 i)‖ ≤
      ‖(⟨_, hr⟩ : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) q)‖ *
        ‖(⟨_, memℓp_fibreProd x n⟩ : lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) p)‖ :=
  (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (fibre_holder hr x).1)
    (FiberTrivialization.weight_nonneg n)).trans (fibre_holder hr x).2

variable {S : M → ℝ} {B : ℝ}

/-- The output estimate before bundling. -/
private theorem multiConv_bound (h : FibreBound (FiberTrivialization.weight (E := E)) d q S)
    (τ : M → 𝕜) (hB : ∀ n, ‖τ n‖ * S n ≤ B) (x : Fin d → WeightedLp M E p) :
    ∃ hm : Memℓp (fun n => FiberTrivialization.equiv (E := E) n
      (τ n * ∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, coeff (x i) (k.1 i))) p,
      ‖(⟨_, hm⟩ : WeightedLp M E p)‖ ≤ B * ∏ i, ‖x i‖ := by
  obtain ⟨hN, hNle⟩ := fibreProd_norm x
  let N : lp (fun _ : M => ℝ) p := ⟨_, hN⟩
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (h.nonneg 0)).trans (hB 0)
  have hout (n : M) : ‖FiberTrivialization.equiv (E := E) n
      (τ n * ∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, coeff (x i) (k.1 i))‖ ≤
        B * ‖(⟨fibreProd x n, memℓp_fibreProd x n⟩ :
          lp (fun _ : {k : Fin d → M // ∑ i, k i = n} => ℝ) p)‖ := by
    rw [FiberTrivialization.norm_equiv_apply, norm_mul, mul_assoc,
      mul_comm _ (FiberTrivialization.weight (E := E) n)]
    refine (mul_le_mul_of_nonneg_left (mul_norm_tsum_prod_coeff_le (h.mem n) x)
      (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (h.le n) (norm_nonneg _)).trans (hB n)) (lp.norm_nonneg' _)
  refine ⟨(hN.const_mul B).mono hout, ?_⟩
  refine (lp.norm_mono exponent_ne_zero (y := B • N) fun n => (hout n).trans_eq ?_).trans ?_
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg hB0 (lp.norm_nonneg' _))]
  · rw [lp.norm_const_smul exponent_ne_zero, Real.norm_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_left hNle hB0

/-- **Membership of the `d`-fold convolution with multiplier**: under a fibre bound with profile
`S` and `‖τ n‖ S n ≤ B`, the sequence `n ↦ τ n ∑' k, ∏ i, coeff (x i) (k i)` lies in
`WeightedLp M E p`. -/
theorem memℓp_mul_tsum_prod_coeff (h : FibreBound (FiberTrivialization.weight (E := E)) d q S)
    (τ : M → 𝕜) (hB : ∀ n, ‖τ n‖ * S n ≤ B) (x : Fin d → WeightedLp M E p) :
    Memℓp (fun n => FiberTrivialization.equiv (E := E) n
      (τ n * ∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, coeff (x i) (k.1 i))) p :=
  (multiConv_bound h τ hB x).fst

/-- **The `d`-fold convolution estimate**: under the hypotheses of `memℓp_mul_tsum_prod_coeff`,
the norm of `n ↦ τ n ∑' k, ∏ i, coeff (x i) (k i)` is at most `B ∏ i, ‖x i‖`. -/
theorem norm_mul_tsum_prod_coeff_le (h : FibreBound (FiberTrivialization.weight (E := E)) d q S)
    (τ : M → 𝕜) (hB : ∀ n, ‖τ n‖ * S n ≤ B) (x : Fin d → WeightedLp M E p) :
    ‖(⟨_, memℓp_mul_tsum_prod_coeff h τ hB x⟩ : WeightedLp M E p)‖ ≤ B * ∏ i, ‖x i‖ :=
  (multiConv_bound h τ hB x).snd

end Estimate

/-! ### The bounded `d`-linear map -/

section Multilinear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {M : Type*}
  [AddCommMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [p.HolderConjugate q]
  {d : ℕ} {S : M → ℝ} {B : ℝ}

omit [CompleteSpace 𝕜] [AddCommMonoid M] [Fact (1 ≤ p)] in
/-- One factor of the product replaced: `∏ i, coeff (update x j y i) (k i)` is `coeff y (k j)`
times the product of the other factors. -/
private theorem prod_coeff_update [DecidableEq (Fin d)] (x : Fin d → WeightedLp M E p)
    (j : Fin d) (y : WeightedLp M E p) (k : Fin d → M) :
    ∏ i, coeff (Function.update x j y i) (k i) =
      coeff y (k j) * ∏ i ∈ Finset.univ \ {j}, coeff (x i) (k i) := by
  simp only [Function.apply_update (fun i (z : WeightedLp M E p) => coeff z (k i))]
  exact Finset.prod_update_of_mem (Finset.mem_univ j) _ _

/-- **The `d`-fold convolution with multiplier** as a bounded `d`-linear map
`multiConv h τ hB : WeightedLp M E p [×d]→L[𝕜] WeightedLp M E p`, for a fibre bound `h` of the
frame weight with profile `S` at the Hölder conjugate exponent `q` of `p` and a multiplier `τ`
with `‖τ n‖ S n ≤ B`: the coordinates are `τ n ∑' k, ∏ i, coeff (x i) (k i)` over the fibre
`{k : Fin d → M // ∑ i, k i = n}` (`coeff_multiConv`) and `‖multiConv h τ hB x‖ ≤ B ∏ i, ‖x i‖`
(`norm_multiConv_apply_le`). -/
def multiConv (h : FibreBound (FiberTrivialization.weight (E := E)) d q S) (τ : M → 𝕜)
    (hB : ∀ n, ‖τ n‖ * S n ≤ B) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin d => WeightedLp M E p) (WeightedLp M E p) :=
  MultilinearMap.mkContinuous
    { toFun x := ⟨_, memℓp_mul_tsum_prod_coeff h τ hB x⟩
      map_update_add' x j a b := ext_coeff <| funext fun n => by
        simp only [coeff_add, Pi.add_apply, coeff_mk_equiv, ← mul_add]
        rw [← (summable_fibre_norm_prod_coeff (h.mem n) (Function.update x j a)).of_norm.tsum_add
          (summable_fibre_norm_prod_coeff (h.mem n) (Function.update x j b)).of_norm]
        exact congrArg _ (tsum_congr fun k => by
          simp only [prod_coeff_update, coeff_add, Pi.add_apply, add_mul])
      map_update_smul' x j c a := ext_coeff <| funext fun n => by
        simp only [coeff_smul, Pi.smul_apply, smul_eq_mul, coeff_mk_equiv]
        rw [mul_left_comm c]
        refine congrArg (τ n * ·) ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun k => by
          simp only [prod_coeff_update, coeff_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    B fun x => norm_mul_tsum_prod_coeff_le h τ hB x

variable (h : FibreBound (FiberTrivialization.weight (E := E)) d q S) (τ : M → 𝕜)
  (hB : ∀ n, ‖τ n‖ * S n ≤ B)

/-- **The coefficient computation**:
`coeff (multiConv h τ hB x) n = τ n * ∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, coeff (x i) (k i)`. -/
@[simp] theorem coeff_multiConv (x : Fin d → WeightedLp M E p) (n : M) :
    coeff (multiConv h τ hB x) n =
      τ n * ∑' k : {k : Fin d → M // ∑ i, k i = n}, ∏ i, coeff (x i) (k.1 i) :=
  coeff_mk_equiv _ _ n

/-- `‖multiConv h τ hB x‖ ≤ B ∏ i, ‖x i‖`. -/
theorem norm_multiConv_apply_le (x : Fin d → WeightedLp M E p) :
    ‖multiConv h τ hB x‖ ≤ B * ∏ i, ‖x i‖ :=
  norm_mul_tsum_prod_coeff_le h τ hB x

/-- `‖multiConv h τ hB‖ ≤ B`. -/
theorem opNorm_multiConv_le : ‖multiConv (p := p) h τ hB‖ ≤ B :=
  MultilinearMap.mkContinuous_norm_le _ ((mul_nonneg (norm_nonneg _) (h.nonneg 0)).trans (hB 0)) _

end Multilinear

end RadiiPolynomial.WeightedLp

end
