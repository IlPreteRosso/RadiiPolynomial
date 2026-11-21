import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Nonnegative series over tuples

The product formula for nonnegative real series over tuples. No sequence-space carrier is used.

* `NormHelpers.hasSum_pi_prod`: if `HasSum (f i) (s i)` for nonnegative families
  `f i : ι → ℝ`, `i : Fin d`, then `∑_{k : Fin d → ι} ∏ i, f i (k i)` has sum `∏ i, s i` (at
  `d = 0` the only tuple is the empty one and both sides are `1`).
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

end RadiiPolynomial.NormHelpers
