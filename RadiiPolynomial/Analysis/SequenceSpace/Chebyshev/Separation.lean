import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-!
# Chebyshev coefficients are determined by the function on `[-1, 1]`

The evaluator `l1Chebyshev.eval` reads the slots `n ≥ 0` only. Two elements that represent the same
function on `[-1, 1]` therefore agree in these slots, and nothing follows for the slots `n < 0`.
`l1Chebyshev.eq_of_eval_eq` asks that the negative slots of both elements vanish.

The complex evaluator `lpOneAlg.chebEval` sums over all of `ℤ`; its separation theorem
`lpOneAlg.eq_of_chebEval_eq` is for reflection-fixed elements.
-/

open Set

namespace RadiiPolynomial.l1Chebyshev

variable {ν : PosReal} [Fact (1 ≤ (ν : ℝ))]

private theorem toSeq_eq_zero_of_eval_eq_zero {x : l1Chebyshev ν}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, eval x t = 0) (n : ℕ) : toSeq x n = 0 := by
  let s := symmetrize x
  let c : ℤ → ℂ := fun k => (lpOneAlg.toRealSeq s k : ℂ)
  have hc : Summable fun k => ‖c k‖ := by
    simpa only [c, Complex.norm_real] using
      WeightedLp.Bilateral.summable_norm_toRealSeq (𝕜 := ℝ) ν s
  have hs (t : ℝ) : eval s t = eval x t := by
    simp only [eval, s, symmetrize_toSeq, Int.natAbs_natCast, Int.natAbs_zero, Nat.cast_zero]
  have hR : Fourier.realization c = 0 := by
    funext θ
    have hd := evalLaurentC_circle_eq_eval ν s (symmetrize_isSymmetric x) θ
    rw [evalLaurentC_apply, hs, h _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩,
      Complex.ofReal_zero] at hd
    refine (tsum_congr fun k : ℤ => ?_).trans hd
    change c k * _ = c k * _
    rw [← Complex.exp_intCast_mul]
    ring_nf
  have hn : (toSeq s n : ℂ) = 0 := congrFun (Fourier.eq_zero_of_realization_eq_zero hc hR) n
  rwa [Complex.ofReal_eq_zero, symmetrize_toSeq, Int.natAbs_natCast] at hn

/-- Two elements with zero negative slots and equal values on `[-1, 1]` are equal. -/
theorem eq_of_eval_eq {x y : l1Chebyshev ν}
    (hx : ∀ k : ℕ, toSeq x (Int.negSucc k) = 0) (hy : ∀ k : ℕ, toSeq y (Int.negSucc k) = 0)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, eval x t = eval y t) : x = y := by
  refine ext_natCast_negSucc (fun n => ?_) fun k => (hx k).trans (hy k).symm
  have hz : toSeq (x - y) n = 0 := toSeq_eq_zero_of_eval_eq_zero (fun t ht => by
    change evalAtCLM t (abs_le.mpr ht) (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h t ht)) n
  rwa [toSeq_sub, sub_eq_zero] at hz

end RadiiPolynomial.l1Chebyshev
