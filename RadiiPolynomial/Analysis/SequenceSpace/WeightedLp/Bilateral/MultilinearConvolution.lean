import RadiiPolynomial.Analysis.Norm.FibreSum
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Module
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# The smoothed `d`-fold convolution on weighted ℓ²

Let `m : ℤ → ℝ` be a positive weight (`[PosWeight m]`), `X = WeightedLp ℤ (WeightedScalar 𝕜 m) 2`
and `d : ℕ`. For `x : Fin d → X` and `n : ℤ` the sums run over the fibre
`{k : Fin d → ℤ // ∑ i, k i = n}` of the sum map:

* the raw `d`-fold convolution `multiConvCoeff x n = ∑' k, ∏ i, coeff (x i) (k i)`;
* the squared ratio `fibreRatioSq m d n k = (m n / ∏ i, m (k i)) ^ 2`, whose sum over the fibre
  is `S_d(n)`;
* the fibre energy `fibreEnergy x n = ∑' k, ∏ i, (‖coeff (x i) (k i)‖ * m (k i)) ^ 2`.

The weighted tensor `k ↦ ∏ i, ‖coeff (x i) (k i)‖ * m (k i)` on `Fin d → ℤ` has squared ℓ² norm
`∏ i, ‖x i‖ ^ 2` (`hasSum_prod_sq_normMag`), and the fibres partition `Fin d → ℤ`, which gives the
energy identity `∑ n, fibreEnergy x n = ∏ i, ‖x i‖ ^ 2` (`hasSum_fibreEnergy`). On one fibre with
`S_d(n)` finite, Cauchy–Schwarz gives the absolute convergence of the raw series
(`summable_norm_prod_coeff`) and `m n * ‖multiConvCoeff x n‖ ≤ √S_d(n) * √(fibreEnergy x n)`
(`mul_norm_multiConvCoeff_le`).

For a multiplier `τ : ℤ → 𝕜` with `‖τ n‖ * √S_d(n) ≤ B` at every `n`, the sequence
`n ↦ τ n * multiConvCoeff x n` lies in `X` with norm at most `B * ∏ i, ‖x i‖`
(`memℓp_multiConv`, `norm_multiConv_le`): the push-forward of the weighted tensor along the sum map
(`NormHelpers.summable_and_tsum_sq_fibre_le`). Over complete scalars it is `d`-linear
(`multiConvML`), and over complete nontrivially normed scalars it is the bounded `d`-linear map
`multiConvCMM : X [×d]→L[𝕜] X` with `‖multiConvCMM x‖ ≤ B * ∏ i, ‖x i‖`
(`norm_multiConvCMM_apply_le`).

Splitting off the first index of a tuple through `Fin.cons` (`fibreConsEquiv`) gives the raw
recursion `multiConvCoeff (Fin.cons x₀ xs) n = ∑' j, coeff x₀ j * multiConvCoeff xs (n − j)`
(`multiConvCoeff_cons`) and the ratio recursion
`S_{d+1}(n) = ∑' j, (m n / (m j * m (n − j))) ^ 2 * S_d(n − j)` (`hasSum_fibreRatioSq_succ`, with
the summability criterion `summable_fibreRatioSq_succ_iff`), from `S_1 ≡ 1`
(`hasSum_fibreRatioSq_one`).

The raw convolution does not depend on the order of its arguments (`multiConvCoeff_comp_perm`).
For finitely supported arguments the fibre families have finite support
(`summable_prod_coeff_of_support`, and `summable_prod_coeff_of_support_of_ne` when one argument
is free), a finitely supported first argument turns the recursion into the finite sum
`multiConvCoeff (Fin.cons x₀ xs) n = ∑ j ∈ F, coeff x₀ j * multiConvCoeff xs (n − j)`
(`multiConvCoeff_cons_eq_sum`), and the raw convolution vanishes off the sumset of the supports
(`multiConvCoeff_eq_zero_of_notMem_image_sum`). With every argument but one equal to a finitely supported
`a`, the raw convolution is the convolution of the free argument with the power
`multiConvCoeff (fun _ => a)` (`multiConvCoeff_update_const`). A multiplier bound
`‖τ n‖ * √S_{d+1}(n) ≤ B` bounds `τ` (`bddAbove_norm_of_mul_sqrt_le`).

Only the positivity of the weight is used; the arity `d` is arbitrary (at `d = 0` the only tuple is
the empty one, on the fibre of `0`).
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.WeightedLp.Bilateral

open RadiiPolynomial.NormHelpers

/-- The squared ratio on the fibre `{k : Fin d → ℤ // ∑ i, k i = n}`:
`fibreRatioSq m d n k = (m n / ∏ i, m (k i)) ^ 2`. Its sum over the fibre is `S_d(n)`. -/
def fibreRatioSq (m : ℤ → ℝ) (d : ℕ) (n : ℤ) (k : {k : Fin d → ℤ // ∑ i, k i = n}) : ℝ :=
  (m n / ∏ i, m (k.1 i)) ^ 2

/-- The squared ratio is nonnegative. -/
private theorem fibreRatioSq_nonneg (m : ℤ → ℝ) (d : ℕ) (n : ℤ)
    (k : {k : Fin d → ℤ // ∑ i, k i = n}) : 0 ≤ fibreRatioSq m d n k :=
  sq_nonneg _

section Fibre

variable {𝕜 : Type*} [NormedField 𝕜] {m : ℤ → ℝ} [PosWeight m] {d : ℕ}

/-- The raw `d`-fold convolution of `x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2` at `n`:
`∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, ∏ i, coeff (x i) (k i)` (a `tsum`: `0` when the series
is not summable). -/
def multiConvCoeff (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (n : ℤ) : 𝕜 :=
  ∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, ∏ i, coeff (x i) (k.1 i)

/-- The fibre energy of `x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2` at `n`:
`∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, ∏ i, (‖coeff (x i) (k i)‖ * m (k i)) ^ 2`. -/
def fibreEnergy (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (n : ℤ) : ℝ :=
  ∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, ∏ i, (‖coeff (x i) (k.1 i)‖ * m (k.1 i)) ^ 2

omit [PosWeight m] in
/-- The ratio identity `(m n / ∏ i, m (k i)) * ∏ i, a i * m (k i) = m n * ∏ i, a i`. -/
private theorem ratio_mul_prod (hm : ∀ j, m j ≠ 0) (n : ℤ) (k : Fin d → ℤ) (a : Fin d → ℝ) :
    m n / (∏ i, m (k i)) * ∏ i, (a i * m (k i)) = m n * ∏ i, a i := by
  rw [Finset.prod_mul_distrib, mul_left_comm,
    div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hm (k i)), mul_comm]

/-- The squared normalized magnitudes of `x ∈ WeightedLp ℤ (WeightedScalar 𝕜 m) 2` have sum
`‖x‖ ^ 2`. -/
theorem hasSum_sq_normMag (x : WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    HasSum (fun k => (‖coeff x k‖ * m k) ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_apply_eq,
    WeightedScalar.fiberTrivialization_weight] using h

/-- **The weighted tensor**: the squares of `k ↦ ∏ i, ‖coeff (x i) (k i)‖ * m (k i)` on
`Fin d → ℤ` have sum `∏ i, ‖x i‖ ^ 2`. -/
theorem hasSum_prod_sq_normMag (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    HasSum (fun k : Fin d → ℤ => ∏ i, (‖coeff (x i) (k i)‖ * m (k i)) ^ 2) (∏ i, ‖x i‖ ^ 2) :=
  hasSum_pi_prod (f := fun i k => (‖coeff (x i) k‖ * m k) ^ 2) (fun _ _ => sq_nonneg _)
    fun i => hasSum_sq_normMag (x i)

/-- **The energy identity**: the fibre energies have sum `∏ i, ‖x i‖ ^ 2`. -/
theorem hasSum_fibreEnergy (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    HasSum (fibreEnergy x) (∏ i, ‖x i‖ ^ 2) :=
  (hasSum_prod_sq_normMag x).tsum_fiberwise fun k => ∑ i, k i

/-- Cauchy–Schwarz on one fibre, before dividing by `m n`. -/
private theorem summable_and_tsum_mul_norm_le {n : ℤ} (hS : Summable (fibreRatioSq m d n))
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    (Summable fun k : {k : Fin d → ℤ // ∑ i, k i = n} => m n * ‖∏ i, coeff (x i) (k.1 i)‖) ∧
      ∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, m n * ‖∏ i, coeff (x i) (k.1 i)‖ ≤
        √(∑' k, fibreRatioSq m d n k) * √(fibreEnergy x n) := by
  have h := summable_and_tsum_mul_le_sqrt
    (f := fun k : {k : Fin d → ℤ // ∑ i, k i = n} => m n / ∏ i, m (k.1 i))
    (g := fun k => ∏ i, ‖coeff (x i) (k.1 i)‖ * m (k.1 i))
    (fun _ => div_nonneg (PosWeight.weight_nonneg n)
      (Finset.prod_nonneg fun _ _ => PosWeight.weight_nonneg _))
    (fun _ => Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (PosWeight.weight_nonneg _))
    hS (((hasSum_prod_sq_normMag x).summable.subtype _).congr fun _ => Finset.prod_pow _ _ _)
  simp only [ratio_mul_prod PosWeight.weight_ne_zero, ← norm_prod, ← Finset.prod_pow] at h
  exact h

/-- **Absolute convergence on one fibre**: if the squared ratio is summable on the fibre of `n`,
the family `k ↦ ∏ i, coeff (x i) (k i)` is absolutely summable on that fibre. -/
theorem summable_norm_prod_coeff {n : ℤ} (hS : Summable (fibreRatioSq m d n))
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    Summable fun k : {k : Fin d → ℤ // ∑ i, k i = n} => ‖∏ i, coeff (x i) (k.1 i)‖ :=
  (summable_mul_left_iff (PosWeight.weight_ne_zero n)).1 (summable_and_tsum_mul_norm_le hS x).1

/-- The triangle inequality on one fibre, multiplied by `m n`. -/
private theorem mul_norm_multiConvCoeff_le_tsum {n : ℤ} (hS : Summable (fibreRatioSq m d n))
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    m n * ‖multiConvCoeff x n‖ ≤
      ∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, m n * ‖∏ i, coeff (x i) (k.1 i)‖ :=
  (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (summable_norm_prod_coeff hS x))
    (PosWeight.weight_nonneg n)).trans_eq tsum_mul_left.symm

/-- **The pointwise estimate** (Cauchy–Schwarz on the fibre of `n`): if the squared ratio is
summable on that fibre, `m n * ‖multiConvCoeff x n‖ ≤ √S_d(n) * √(fibreEnergy x n)`. -/
theorem mul_norm_multiConvCoeff_le {n : ℤ} (hS : Summable (fibreRatioSq m d n))
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    m n * ‖multiConvCoeff x n‖ ≤ √(∑' k, fibreRatioSq m d n k) * √(fibreEnergy x n) :=
  (mul_norm_multiConvCoeff_le_tsum hS x).trans (summable_and_tsum_mul_norm_le hS x).2

/-- The squared normalized magnitudes of `n ↦ τ n * multiConvCoeff x n`: the push-forward of the
weighted tensor along the sum map. -/
private theorem summable_and_tsum_sq_normMag_le (hS : ∀ n, Summable (fibreRatioSq m d n))
    (τ : ℤ → 𝕜) {B : ℝ} (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    (Summable fun n => (‖τ n * multiConvCoeff x n‖ * m n) ^ 2) ∧
      ∑' n, (‖τ n * multiConvCoeff x n‖ * m n) ^ 2 ≤ B ^ 2 * ∏ i, ‖x i‖ ^ 2 := by
  have hc (n : ℤ) (k : {k : Fin d → ℤ // ∑ i, k i = n}) :
      ‖τ (∑ i, k.1 i)‖ * (m (∑ i, k.1 i) / ∏ i, m (k.1 i)) = ‖τ n‖ * (m n / ∏ i, m (k.1 i)) := by
    rw [k.2]
  obtain ⟨hsum, hle⟩ := summable_and_tsum_sq_fibre_le (fun k : Fin d → ℤ => ∑ i, k i)
    (c := fun k => ‖τ (∑ i, k i)‖ * (m (∑ i, k i) / ∏ i, m (k i)))
    (u := fun k => ∏ i, ‖coeff (x i) (k i)‖ * m (k i))
    (fun _ => mul_nonneg (norm_nonneg _) (div_nonneg (PosWeight.weight_nonneg _)
      (Finset.prod_nonneg fun _ _ => PosWeight.weight_nonneg _)))
    (fun _ => Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (PosWeight.weight_nonneg _))
    (fun n => ((hS n).mul_left (‖τ n‖ ^ 2)).congr fun k => by
      rw [hc, mul_pow]
      rfl)
    (fun n => by
      have h := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hB n) 2
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg (fibreRatioSq_nonneg m d n)), ← tsum_mul_left] at h
      refine (tsum_congr fun k => ?_).trans_le h
      rw [hc, mul_pow]
      rfl)
    (((hasSum_prod_sq_normMag x).summable).congr fun _ => Finset.prod_pow _ _ _)
  have hpt (n : ℤ) : (‖τ n * multiConvCoeff x n‖ * m n) ^ 2 ≤
      (∑' k : {k : Fin d → ℤ // ∑ i, k i = n}, ‖τ (∑ i, k.1 i)‖ *
        (m (∑ i, k.1 i) / ∏ i, m (k.1 i)) * ∏ i, ‖coeff (x i) (k.1 i)‖ * m (k.1 i)) ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (PosWeight.weight_nonneg n)) ?_ 2
    rw [tsum_congr fun k => by rw [hc, mul_assoc, ratio_mul_prod PosWeight.weight_ne_zero,
      ← norm_prod], tsum_mul_left, norm_mul, mul_assoc, mul_comm ‖multiConvCoeff x n‖]
    exact mul_le_mul_of_nonneg_left (mul_norm_multiConvCoeff_le_tsum (hS n) x) (norm_nonneg _)
  have hmag := hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hmag, (hmag.tsum_le_tsum hpt hsum).trans (hle.trans_eq ?_)⟩
  rw [← (hasSum_prod_sq_normMag x).tsum_eq]
  exact congrArg _ (tsum_congr fun _ => (Finset.prod_pow _ _ _).symm)

/-- **Membership of the smoothed convolution**: if the squared ratio is summable on every fibre
and `‖τ n‖ * √S_d(n) ≤ B` for every `n`, then `n ↦ τ n * multiConvCoeff x n` lies in
`WeightedLp ℤ (WeightedScalar 𝕜 m) 2`. -/
theorem memℓp_multiConv (hS : ∀ n, Summable (fibreRatioSq m d n)) (τ : ℤ → 𝕜) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    Memℓp (fun n => FiberTrivialization.equiv (E := WeightedScalar 𝕜 m) n
      (τ n * multiConvCoeff x n)) 2 :=
  memℓp_gen <| (summable_and_tsum_sq_normMag_le hS τ hB x).1.congr fun n => by
    rw [FiberTrivialization.norm_equiv_apply, WeightedScalar.fiberTrivialization_weight,
      ENNReal.toReal_ofNat, Real.rpow_two]

/-- **The smoothed convolution estimate**: under the hypotheses of `memℓp_multiConv`, the norm of
`n ↦ τ n * multiConvCoeff x n` in `WeightedLp ℤ (WeightedScalar 𝕜 m) 2` is at most
`B * ∏ i, ‖x i‖`. -/
theorem norm_multiConv_le (hS : ∀ n, Summable (fibreRatioSq m d n)) (τ : ℤ → 𝕜) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    ‖(⟨_, memℓp_multiConv hS τ hB x⟩ : WeightedLp ℤ (WeightedScalar 𝕜 m) 2)‖ ≤
      B * ∏ i, ‖x i‖ := by
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans (hB 0)
  refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hB0
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, ← Finset.prod_pow]
  refine (tsum_congr fun n => ?_).trans_le (summable_and_tsum_sq_normMag_le hS τ hB x).2
  rw [FiberTrivialization.norm_equiv_apply, WeightedScalar.fiberTrivialization_weight]

end Fibre

section Multilinear

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {m : ℤ → ℝ} [PosWeight m] {d : ℕ}

omit [CompleteSpace 𝕜] in
/-- One factor of the product replaced: `∏ i, coeff (update x j y i) (k i)` is
`coeff y (k j)` times the product of the other factors. -/
private theorem prod_coeff_update [DecidableEq (Fin d)]
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (j : Fin d)
    (y : WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (k : Fin d → ℤ) :
    ∏ i, coeff (Function.update x j y i) (k i) =
      coeff y (k j) * ∏ i ∈ Finset.univ \ {j}, coeff (x i) (k i) := by
  simp only [Function.apply_update
    (fun i (z : WeightedLp ℤ (WeightedScalar 𝕜 m) 2) => coeff z (k i))]
  exact Finset.prod_update_of_mem (Finset.mem_univ j) _ _

/-- The raw `d`-fold convolution is additive in each factor on a fibre with summable squared
ratio. -/
theorem multiConvCoeff_update_add [DecidableEq (Fin d)] {n : ℤ}
    (hS : Summable (fibreRatioSq m d n)) (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
    (j : Fin d) (a b : WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    multiConvCoeff (Function.update x j (a + b)) n =
      multiConvCoeff (Function.update x j a) n + multiConvCoeff (Function.update x j b) n := by
  rw [multiConvCoeff, multiConvCoeff, multiConvCoeff,
    ← (summable_norm_prod_coeff hS (Function.update x j a)).of_norm.tsum_add
      (summable_norm_prod_coeff hS (Function.update x j b)).of_norm]
  exact tsum_congr fun k => by simp only [prod_coeff_update, coeff_add, Pi.add_apply, add_mul]

omit [CompleteSpace 𝕜] in
/-- The raw `d`-fold convolution is homogeneous in each factor. -/
theorem multiConvCoeff_update_smul [DecidableEq (Fin d)] {n : ℤ}
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (j : Fin d) (c : 𝕜)
    (a : WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    multiConvCoeff (Function.update x j (c • a)) n =
      c * multiConvCoeff (Function.update x j a) n := by
  rw [multiConvCoeff, multiConvCoeff, ← tsum_mul_left]
  exact tsum_congr fun k => by
    simp only [prod_coeff_update, coeff_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The smoothed `d`-fold convolution as a `d`-linear map**
`(Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) → WeightedLp ℤ (WeightedScalar 𝕜 m) 2`
(complete scalars), `x ↦ (n ↦ τ n * multiConvCoeff x n)`. -/
def multiConvML (hS : ∀ n, Summable (fibreRatioSq m d n)) (τ : ℤ → 𝕜) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B) :
    MultilinearMap 𝕜 (fun _ : Fin d => WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
      (WeightedLp ℤ (WeightedScalar 𝕜 m) 2) where
  toFun x := ⟨_, memℓp_multiConv hS τ hB x⟩
  map_update_add' x j a b := ext_coeff <| funext fun n => by
    simp only [coeff_add, Pi.add_apply, coeff_mk_equiv, multiConvCoeff_update_add (hS n), mul_add]
  map_update_smul' x j c a := ext_coeff <| funext fun n => by
    simp only [coeff_smul, Pi.smul_apply, smul_eq_mul, coeff_mk_equiv, multiConvCoeff_update_smul]
    exact mul_left_comm _ _ _

end Multilinear

section Bounded

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {m : ℤ → ℝ} [PosWeight m]
  {d : ℕ}

/-- **The smoothed `d`-fold convolution** as a bounded `d`-linear map
`WeightedLp ℤ (WeightedScalar 𝕜 m) 2 [×d]→L[𝕜] WeightedLp ℤ (WeightedScalar 𝕜 m) 2` for a
positive weight `m`, a multiplier `τ` and a bound `‖τ n‖ * √S_d(n) ≤ B`, with coefficients
`τ n * multiConvCoeff x n` (`coeff_multiConvCMM`) and `‖multiConvCMM hS τ hB x‖ ≤ B * ∏ i, ‖x i‖`
(`norm_multiConvCMM_apply_le`). -/
def multiConvCMM (hS : ∀ n, Summable (fibreRatioSq m d n)) (τ : ℤ → 𝕜) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin d => WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
      (WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :=
  (multiConvML hS τ hB).mkContinuous B fun x => norm_multiConv_le hS τ hB x

/-- The coefficients of the smoothed convolution:
`coeff (multiConvCMM hS τ hB x) n = τ n * multiConvCoeff x n`. -/
@[simp] theorem coeff_multiConvCMM (hS : ∀ n, Summable (fibreRatioSq m d n)) (τ : ℤ → 𝕜) {B : ℝ}
    (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (n : ℤ) :
    coeff (multiConvCMM hS τ hB x) n = τ n * multiConvCoeff x n :=
  coeff_mk_equiv _ _ n

/-- `‖multiConvCMM hS τ hB x‖ ≤ B * ∏ i, ‖x i‖`. -/
theorem norm_multiConvCMM_apply_le (hS : ∀ n, Summable (fibreRatioSq m d n)) (τ : ℤ → 𝕜)
    {B : ℝ} (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m d n k) ≤ B)
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) :
    ‖multiConvCMM hS τ hB x‖ ≤ B * ∏ i, ‖x i‖ :=
  norm_multiConv_le hS τ hB x

end Bounded

section Recursion

/-- **Splitting off the first index**: a tuple of the fibre of `n` in `Fin (d + 1) → ℤ` is its
first index `j` together with a tuple of the fibre of `n − j` in `Fin d → ℤ`; the inverse is
`⟨j, k⟩ ↦ Fin.cons j k`. -/
def fibreConsEquiv (d : ℕ) (n : ℤ) :
    {k : Fin (d + 1) → ℤ // ∑ i, k i = n} ≃ Σ j : ℤ, {k : Fin d → ℤ // ∑ i, k i = n - j} where
  toFun k := ⟨k.1 0, Fin.tail k.1, eq_sub_of_add_eq' ((Fin.sum_univ_succ k.1).symm.trans k.2)⟩
  invFun p := ⟨Fin.cons p.1 p.2.1, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, p.2.2]
    ring⟩
  left_inv k := Subtype.ext (Fin.cons_self_tail k.1)
  right_inv _ := rfl

/-- The inverse of `fibreConsEquiv` is `Fin.cons`: the tuple of `(fibreConsEquiv d n).symm ⟨j, k⟩`
is `Fin.cons j k`. -/
@[simp] theorem coe_fibreConsEquiv_symm_apply (d : ℕ) (n : ℤ)
    (p : Σ j : ℤ, {k : Fin d → ℤ // ∑ i, k i = n - j}) :
    (((fibreConsEquiv d n).symm p : {k : Fin (d + 1) → ℤ // ∑ i, k i = n}) : Fin (d + 1) → ℤ) =
      Fin.cons p.1 p.2.1 :=
  rfl

section Raw

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {m : ℤ → ℝ} [PosWeight m] {d : ℕ}

/-- **The raw recursion**: if the `(d + 1)`-fold family of products is summable on the fibre of
`n`, then `multiConvCoeff (Fin.cons x₀ xs) n = ∑' j, coeff x₀ j * multiConvCoeff xs (n − j)`. -/
theorem multiConvCoeff_cons (x₀ : WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
    (xs : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) {n : ℤ}
    (h : Summable fun k : {k : Fin (d + 1) → ℤ // ∑ i, k i = n} =>
      ∏ i, coeff ((Fin.cons x₀ xs : Fin (d + 1) → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) i) (k.1 i)) :
    multiConvCoeff (Fin.cons x₀ xs : Fin (d + 1) → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) n =
      ∑' j, coeff x₀ j * multiConvCoeff xs (n - j) := by
  rw [multiConvCoeff, ← (fibreConsEquiv d n).symm.tsum_eq]
  refine ((fibreConsEquiv d n).symm.summable_iff.2 h).tsum_sigma.trans (tsum_congr fun j => ?_)
  rw [multiConvCoeff, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [Function.comp_apply, coe_fibreConsEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]

end Raw

variable {m : ℤ → ℝ} [PosWeight m] {d : ℕ}

/-- The squared ratio at `Fin.cons j k` splits into the two-factor ratio and the ratio of `k`. -/
private theorem fibreRatioSq_cons (n j : ℤ) (k : {k : Fin d → ℤ // ∑ i, k i = n - j}) :
    fibreRatioSq m (d + 1) n ((fibreConsEquiv d n).symm ⟨j, k⟩) =
      (m n / (m j * m (n - j))) ^ 2 * fibreRatioSq m d (n - j) k := by
  have hj := PosWeight.weight_ne_zero (w := m) j
  have hnj := PosWeight.weight_ne_zero (w := m) (n - j)
  have hk : ∏ i, m (k.1 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => PosWeight.weight_ne_zero _
  simp only [fibreRatioSq, coe_fibreConsEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rw [← mul_pow]
  congr 1
  field_simp

/-- The two-factor squared ratio `(m n / (m j * m (n − j))) ^ 2` does not vanish. -/
private theorem ratioSq_ne_zero (n j : ℤ) : (m n / (m j * m (n - j))) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (div_ne_zero (PosWeight.weight_ne_zero n)
    (mul_ne_zero (PosWeight.weight_ne_zero j) (PosWeight.weight_ne_zero (n - j))))

/-- **Summability of the ratio recursion**: the squared ratio is summable on the fibre of `n` in
`Fin (d + 1) → ℤ` if and only if it is summable on every fibre of `Fin d → ℤ` and
`j ↦ (m n / (m j * m (n − j))) ^ 2 * S_d(n − j)` is summable. -/
theorem summable_fibreRatioSq_succ_iff {n : ℤ} :
    Summable (fibreRatioSq m (d + 1) n) ↔ (∀ j, Summable (fibreRatioSq m d (n - j))) ∧
      Summable fun j => (m n / (m j * m (n - j))) ^ 2 * ∑' k, fibreRatioSq m d (n - j) k := by
  rw [← (fibreConsEquiv d n).symm.summable_iff,
    summable_sigma_of_nonneg (f := fibreRatioSq m (d + 1) n ∘ (fibreConsEquiv d n).symm)
      fun _ => sq_nonneg _]
  simp only [Function.comp_apply, fibreRatioSq_cons, tsum_mul_left]
  exact and_congr (forall_congr' fun j => summable_mul_left_iff (ratioSq_ne_zero n j)) Iff.rfl

/-- **The ratio recursion** `S_{d+1}(n) = ∑' j, (m n / (m j * m (n − j))) ^ 2 * S_d(n − j)`: if
the squared ratio is summable on every fibre of `Fin d → ℤ` and the right-hand side is summable
in `j`, the squared ratio on the fibre of `n` in `Fin (d + 1) → ℤ` has that sum. -/
theorem hasSum_fibreRatioSq_succ {n : ℤ} (hS : ∀ j, Summable (fibreRatioSq m d (n - j)))
    (hR : Summable fun j => (m n / (m j * m (n - j))) ^ 2 * ∑' k, fibreRatioSq m d (n - j) k) :
    HasSum (fibreRatioSq m (d + 1) n)
      (∑' j, (m n / (m j * m (n - j))) ^ 2 * ∑' k, fibreRatioSq m d (n - j) k) := by
  have hs := summable_fibreRatioSq_succ_iff.2 ⟨hS, hR⟩
  have he : ∑' k, fibreRatioSq m (d + 1) n k =
      ∑' j, (m n / (m j * m (n - j))) ^ 2 * ∑' k, fibreRatioSq m d (n - j) k := by
    rw [← (fibreConsEquiv d n).symm.tsum_eq]
    exact ((fibreConsEquiv d n).symm.summable_iff.2 hs).tsum_sigma.trans (tsum_congr fun j => by
      simp only [Function.comp_apply, fibreRatioSq_cons, tsum_mul_left])
  exact he ▸ hs.hasSum

/-- **The base of the recursion**: the fibre of `n` in `Fin 1 → ℤ` is one point, where the
squared ratio is `1`; so `S_1(n) = 1`. -/
theorem hasSum_fibreRatioSq_one (n : ℤ) : HasSum (fibreRatioSq m 1 n) 1 := by
  have h : fibreRatioSq m 1 n ⟨fun _ => n, Fin.sum_univ_one _⟩ = 1 := by
    simp only [fibreRatioSq, Finset.univ_unique, Finset.prod_singleton,
      div_self (PosWeight.weight_ne_zero n), one_pow]
  convert hasSum_single (f := fibreRatioSq m 1 n) ⟨fun _ => n, Fin.sum_univ_one _⟩ fun k hk =>
    absurd (Subtype.ext (funext fun i => ?_)) hk
  · exact h.symm
  · rw [Subsingleton.elim i 0]
    exact (Fin.sum_univ_one k.1).symm.trans k.2

end Recursion

section FiniteSupport

variable {𝕜 : Type*} [NormedField 𝕜] {m : ℤ → ℝ} [PosWeight m] {d : ℕ}

/-- Reindexing a tuple by a permutation `σ` maps the fibre of `n` to itself. -/
private def fibrePermEquiv (σ : Equiv.Perm (Fin d)) (n : ℤ) :
    {k : Fin d → ℤ // ∑ i, k i = n} ≃ {k : Fin d → ℤ // ∑ i, k i = n} where
  toFun k := ⟨k.1 ∘ σ, (Equiv.sum_comp σ k.1).trans k.2⟩
  invFun k := ⟨k.1 ∘ σ.symm, (Equiv.sum_comp σ.symm k.1).trans k.2⟩
  left_inv k := Subtype.ext (funext fun i => by simp only [Function.comp_apply,
    Equiv.apply_symm_apply])
  right_inv k := Subtype.ext (funext fun i => by simp only [Function.comp_apply,
    Equiv.symm_apply_apply])

/-- **Permutation invariance**: the raw `d`-fold convolution does not depend on the order of its
arguments, `multiConvCoeff (x ∘ σ) n = multiConvCoeff x n` for every permutation `σ` of
`Fin d`. -/
theorem multiConvCoeff_comp_perm (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
    (σ : Equiv.Perm (Fin d)) (n : ℤ) : multiConvCoeff (x ∘ σ) n = multiConvCoeff x n := by
  rw [multiConvCoeff, multiConvCoeff, ← (fibrePermEquiv σ n).tsum_eq]
  exact tsum_congr fun k => Fintype.prod_equiv σ _ _ fun i => rfl

/-- **Finitely supported arguments**: if every argument `x i` vanishes off a finite set `F i`,
the family `k ↦ ∏ i, coeff (x i) (k i)` has finite support on the fibre of `n`, hence is
summable. -/
theorem summable_prod_coeff_of_support (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
    (F : Fin d → Finset ℤ) (hx : ∀ i, ∀ k ∉ F i, coeff (x i) k = 0) (n : ℤ) :
    Summable fun k : {k : Fin d → ℤ // ∑ i, k i = n} => ∏ i, coeff (x i) (k.1 i) := by
  refine summable_of_hasFiniteSupport (((Fintype.piFinset F).finite_toSet.preimage
    Subtype.val_injective.injOn).subset fun k hk => ?_)
  simp only [Set.mem_preimage, Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  by_contra h
  exact hk (Finset.prod_eq_zero (Finset.mem_univ i) (hx i _ h))

/-- **All arguments but one finitely supported**: if every argument except `x i₀` vanishes off
`F`, the family `k ↦ ∏ i, coeff (x i) (k i)` has finite support on the fibre of `n` (the index
`k i₀` is fixed by the others), hence is summable. -/
theorem summable_prod_coeff_of_support_of_ne (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
    (i₀ : Fin d) (F : Finset ℤ) (hx : ∀ i ≠ i₀, ∀ k ∉ F, coeff (x i) k = 0) (n : ℤ) :
    Summable fun k : {k : Fin d → ℤ // ∑ i, k i = n} => ∏ i, coeff (x i) (k.1 i) := by
  have hinj : Function.Injective fun k : {k : Fin d → ℤ // ∑ i, k i = n} =>
      Function.update k.1 i₀ 0 := fun k k' h => by
    have hne (i : Fin d) (hi : i ≠ i₀) : k.1 i = k'.1 i := by
      simpa only [Function.update_of_ne hi] using congrFun h i
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i = i₀
    · subst hi
      have h1 := Finset.add_sum_erase Finset.univ k.1 (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ k'.1 (Finset.mem_univ i)
      rw [Finset.sum_congr rfl fun j hj => hne j (Finset.ne_of_mem_erase hj), k.2] at h1
      rw [k'.2] at h2
      linarith
    · exact hne i hi
  refine summable_of_hasFiniteSupport (((Fintype.piFinset fun i =>
    if i = i₀ then ({0} : Finset ℤ) else F).finite_toSet.preimage hinj.injOn).subset fun k hk => ?_)
  simp only [Set.mem_preimage, Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, ite_eq_left rfl]
    exact Finset.mem_singleton_self 0
  · rw [Function.update_of_ne hi, ite_eq_right hi]
    by_contra h
    exact hk (Finset.prod_eq_zero (Finset.mem_univ i) (hx i hi _ h))

/-- **A finitely supported first argument**: if `x₀` vanishes off `F` and, for every `j ∈ F`, the
family of `xs` is summable on the fibre of `n − j`, then
`multiConvCoeff (Fin.cons x₀ xs) n = ∑ j ∈ F, coeff x₀ j * multiConvCoeff xs (n − j)`. -/
theorem multiConvCoeff_cons_eq_sum (x₀ : WeightedLp ℤ (WeightedScalar 𝕜 m) 2)
    (xs : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) {F : Finset ℤ}
    (hx₀ : ∀ k ∉ F, coeff x₀ k = 0) {n : ℤ}
    (hxs : ∀ j ∈ F, Summable fun k : {k : Fin d → ℤ // ∑ i, k i = n - j} =>
      ∏ i, coeff (xs i) (k.1 i)) :
    multiConvCoeff (Fin.cons x₀ xs : Fin (d + 1) → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) n =
      ∑ j ∈ F, coeff x₀ j * multiConvCoeff xs (n - j) := by
  have hj (j : ℤ) (hj : j ∈ F) : HasSum
      (fun p : Σ j : ℤ, {k : Fin d → ℤ // ∑ i, k i = n - j} =>
        if p.1 = j then coeff x₀ p.1 * ∏ i, coeff (xs i) (p.2.1 i) else 0)
      (coeff x₀ j * multiConvCoeff xs (n - j)) := by
    refine (Function.Injective.hasSum_iff sigma_mk_injective fun p hp => ?_).1
      (((hxs j hj).hasSum.mul_left (coeff x₀ j)).congr_fun fun k => ?_)
    · obtain ⟨j', k⟩ := p
      refine ite_eq_right fun h => ?_
      have h' : j' = j := h
      subst h'
      exact hp ⟨k, rfl⟩
    · exact ite_eq_left rfl
  have key : HasSum (fun p : Σ j : ℤ, {k : Fin d → ℤ // ∑ i, k i = n - j} =>
      coeff x₀ p.1 * ∏ i, coeff (xs i) (p.2.1 i))
      (∑ j ∈ F, coeff x₀ j * multiConvCoeff xs (n - j)) :=
    (hasSum_sum hj).congr_fun fun p => by
    rw [Finset.sum_ite_eq]
    split_ifs with hp
    · rfl
    · rw [hx₀ _ hp, zero_mul]
  rw [multiConvCoeff, ← (fibreConsEquiv d n).symm.tsum_eq, ← key.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [coe_fibreConsEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **The support of the raw convolution, sumset form**: if every argument `x i` vanishes off
`F i`, then `multiConvCoeff x` vanishes off the sumset
`{∑ i, k i | k i ∈ F i}`. -/
theorem multiConvCoeff_eq_zero_of_notMem_image_sum
    (x : Fin d → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) (F : Fin d → Finset ℤ)
    (hx : ∀ i, ∀ k ∉ F i, coeff (x i) k = 0) {n : ℤ}
    (hn : n ∉ (Fintype.piFinset F).image fun k => ∑ i, k i) : multiConvCoeff x n = 0 := by
  rw [multiConvCoeff]
  refine (tsum_congr fun k => ?_).trans tsum_zero
  obtain ⟨i, hi⟩ : ∃ i, k.1 i ∉ F i := by
    by_contra! h
    exact hn (Finset.mem_image.2 ⟨k.1, Fintype.mem_piFinset.2 h, k.2⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hx i _ hi)

/-- **A tuple with one free slot**: for `a` vanishing off `F`, `h` arbitrary and a slot `i`, the raw
`(e + 1)`-fold convolution of `(a, …, h in slot i, …, a)` is
`∑' l, multiConvCoeff (fun _ : Fin e => a) l * coeff h (n − l)`. -/
theorem multiConvCoeff_update_const [CompleteSpace 𝕜] {e : ℕ}
    (a h : WeightedLp ℤ (WeightedScalar 𝕜 m) 2) {F : Finset ℤ} (ha : ∀ k ∉ F, coeff a k = 0)
    (i : Fin (e + 1)) (n : ℤ) :
    multiConvCoeff (Function.update (fun _ => a) i h) n =
      ∑' l, multiConvCoeff (fun _ : Fin e => a) l * coeff h (n - l) := by
  have hσ : Function.update (fun _ => a) i h ∘ Equiv.swap 0 i =
      (Fin.cons h fun _ : Fin e => a : Fin (e + 1) → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) := by
    rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
    funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rw [Function.update_self, Fin.cons_zero]
    · rw [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ, Function.comp_apply]
  have hs := summable_prod_coeff_of_support_of_ne
    (Fin.cons h fun _ : Fin e => a : Fin (e + 1) → WeightedLp ℤ (WeightedScalar 𝕜 m) 2) 0 F
    (fun i hi k hk => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      rw [Fin.cons_succ]
      exact ha k hk) n
  rw [← multiConvCoeff_comp_perm _ (Equiv.swap 0 i), hσ, multiConvCoeff_cons h _ hs,
    ← (Equiv.subLeft n).tsum_eq]
  exact tsum_congr fun l => by rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- **A bounded multiplier**: if the squared ratio is summable on every fibre of
`Fin (d + 1) → ℤ` and `‖τ n‖ * √S_{d+1}(n) ≤ B` for every `n`, then `‖τ n‖ ≤ B * m 0 ^ d`
(the tuple `(n, 0, …, 0)` gives `S_{d+1}(n) ≥ m 0 ^ (-2d)`). -/
theorem bddAbove_norm_of_mul_sqrt_le (hS : ∀ n, Summable (fibreRatioSq m (d + 1) n))
    {τ : ℤ → 𝕜} {B : ℝ} (hB : ∀ n, ‖τ n‖ * √(∑' k, fibreRatioSq m (d + 1) n k) ≤ B) :
    BddAbove (Set.range fun n => ‖τ n‖) := by
  refine ⟨B * m 0 ^ d, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h0 : 0 < m 0 ^ d := pow_pos (PosWeight.weight_pos 0) d
  have hk : fibreRatioSq m (d + 1) n ((fibreConsEquiv d n).symm ⟨n, fun _ => 0, by
      rw [Finset.sum_const_zero, sub_self]⟩) = ((m 0 ^ d)⁻¹) ^ 2 := by
    simp only [fibreRatioSq, coe_fibreConsEquiv_symm_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_mul_cancel_left₀ (PosWeight.weight_ne_zero n)]
  have hle : (m 0 ^ d)⁻¹ ≤ √(∑' k, fibreRatioSq m (d + 1) n k) := by
    rw [← Real.sqrt_sq (inv_nonneg.2 h0.le), ← hk]
    exact Real.sqrt_le_sqrt ((hS n).le_tsum _ fun _ _ => sq_nonneg _)
  have h := (mul_le_mul_of_nonneg_left hle (norm_nonneg (τ n))).trans (hB n)
  rwa [← div_eq_mul_inv, div_le_iff₀ h0] at h

end FiniteSupport

end RadiiPolynomial.WeightedLp.Bilateral

end
