import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Nonnegative series over tuples and along the fibres of a map

Three facts about nonnegative real series. No sequence-space carrier is used.

* `NormHelpers.hasSum_pi_prod`, the product formula over tuples: if `HasSum (f i) (s i)` for
  nonnegative families `f i : ι → ℝ`, `i : Fin d`, then `∑_{k : Fin d → ι} ∏ i, f i (k i)` has
  sum `∏ i, s i` (at `d = 0` the only tuple is the empty one and both sides are `1`).
* `NormHelpers.summable_and_tsum_mul_le_sqrt`, the Cauchy–Schwarz inequality
  `∑ i, f i * g i ≤ √(∑ i, f i ^ 2) * √(∑ i, g i ^ 2)` for nonnegative families with summable
  squares, together with the summability of the products.
* `NormHelpers.summable_and_tsum_sq_fibre_le`, the push-forward along a map `φ : I → J`: if the
  squares of a nonnegative family `c` have sum at most `B ^ 2` on every fibre `{i // φ i = j}`,
  then the squares of the fibre sums of `c * u` are summable over `J` with total at most
  `B ^ 2 * ∑ i, u i ^ 2`. The fibres partition `I` (`Equiv.sigmaFiberEquiv`), and on each fibre
  the bound is the Cauchy–Schwarz inequality.
-/

namespace RadiiPolynomial.NormHelpers

/-- **The product formula over tuples**: for nonnegative families `f i : ι → ℝ` with
`HasSum (f i) (s i)`, the products `∏ i, f i (k i)` over the tuples `k : Fin d → ι` have sum
`∏ i, s i`. -/
theorem hasSum_pi_prod {ι : Type*} {d : ℕ} {f : Fin d → ι → ℝ} {s : Fin d → ℝ}
    (hf0 : ∀ i k, 0 ≤ f i k) (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun k : Fin d → ι => ∏ i, f i (k i)) (∏ i, s i) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_single (Fin.elim0 : Fin 0 → ι) fun b hb => (hb (Subsingleton.elim _ _)).elim
  | succ d ih =>
    have ht : HasSum (fun k : Fin d → ι => ∏ i : Fin d, f i.succ (k i)) (∏ i : Fin d, s i.succ) :=
      ih (fun i => hf0 i.succ) fun i => hf i.succ
    have hm : HasSum (fun p : ι × (Fin d → ι) => f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i))
        (s 0 * ∏ i : Fin d, s i.succ) :=
      HasSum.mul (f := f 0) (g := fun k : Fin d → ι => ∏ i : Fin d, f i.succ (k i)) (hf 0) ht
        (Summable.mul_of_nonneg (f := f 0) (g := fun k : Fin d → ι => ∏ i : Fin d, f i.succ (k i))
          (hf 0).summable ht.summable (hf0 0) fun k =>
            Finset.prod_nonneg fun i _ => hf0 i.succ (k i))
    rw [Fin.prod_univ_succ]
    refine (Fin.consEquiv (fun _ : Fin (d + 1) => ι)).hasSum_iff.1 (hm.congr_fun fun p => ?_)
    show ∏ i, f i ((Fin.cons p.1 p.2 : Fin (d + 1) → ι) i) = f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]

/-- **The Cauchy–Schwarz inequality for nonnegative series**: if `f` and `g` are nonnegative with
summable squares, then `f * g` is summable and
`∑' i, f i * g i ≤ √(∑' i, f i ^ 2) * √(∑' i, g i ^ 2)`. -/
theorem summable_and_tsum_mul_le_sqrt {ι : Type*} {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hf2 : Summable fun i => f i ^ 2) (hg2 : Summable fun i => g i ^ 2) :
    (Summable fun i => f i * g i) ∧ ∑' i, f i * g i ≤ √(∑' i, f i ^ 2) * √(∑' i, g i ^ 2) := by
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg .two_two hf hg
    (by simpa only [Real.rpow_two] using hf2) (by simpa only [Real.rpow_two] using hg2)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- **The push-forward along the fibres of a map** `φ : I → J`: for nonnegative `c` and `u` with
`∑' i : {i // φ i = j}, c i ^ 2 ≤ B ^ 2` on every fibre and `u ^ 2` summable, the squares of the
fibre sums `∑' i : {i // φ i = j}, c i * u i` are summable over `J`, with total at most
`B ^ 2 * ∑' i, u i ^ 2`. -/
theorem summable_and_tsum_sq_fibre_le {I J : Type*} (φ : I → J) {c u : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hu : ∀ i, 0 ≤ u i) (hS : ∀ j, Summable fun i : {i // φ i = j} => c i ^ 2)
    {B : ℝ} (hB : ∀ j, ∑' i : {i // φ i = j}, c i ^ 2 ≤ B ^ 2) (hU : Summable fun i => u i ^ 2) :
    (Summable fun j => (∑' i : {i // φ i = j}, c i * u i) ^ 2) ∧
      ∑' j, (∑' i : {i // φ i = j}, c i * u i) ^ 2 ≤ B ^ 2 * ∑' i, u i ^ 2 := by
  have hσ : Summable fun p : (Σ j : J, {i // φ i = j}) => u p.2 ^ 2 :=
    (Equiv.sigmaFiberEquiv φ).summable_iff.2 hU
  have hpt (j : J) : (∑' i : {i // φ i = j}, c i * u i) ^ 2 ≤
      B ^ 2 * ∑' i : {i // φ i = j}, u i ^ 2 := by
    have h := (summable_and_tsum_mul_le_sqrt (ι := {i // φ i = j}) (fun i => hc i) (fun i => hu i)
      (hS j) (hσ.sigma_factor j)).2
    refine (pow_le_pow_left₀ (tsum_nonneg fun i : {i // φ i = j} => mul_nonneg (hc i) (hu i)) h
      2).trans ?_
    rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hB j) (tsum_nonneg fun _ => sq_nonneg _)
  have hsum : Summable fun j => B ^ 2 * ∑' i : {i // φ i = j}, u i ^ 2 := hσ.sigma.mul_left _
  have hfib := hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
  refine ⟨hfib, (hfib.tsum_le_tsum hpt hsum).trans_eq ?_⟩
  rw [tsum_mul_left, ← hσ.tsum_sigma]
  exact congrArg _ ((Equiv.sigmaFiberEquiv φ).tsum_eq fun i => u i ^ 2)

end RadiiPolynomial.NormHelpers
