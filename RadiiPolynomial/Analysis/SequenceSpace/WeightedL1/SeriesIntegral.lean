import RadiiPolynomial.Analysis.Calculus.SeriesIntegral
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Observation
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.SymbolAction

/-!
# Weighted remainder for ordinary integration

The interval estimate bounds all the columns and gives a continuous observation.
The optimal cost of the unknown part uses only the omitted columns. No monotonicity
or multiplication condition is required of the weight.
-/

noncomputable section

namespace RadiiPolynomial.SeriesIntegral

open Set WeightedBasis lpOneAlg

variable {l r : ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ}

/-- A weighted tail test on raw coefficients. The lower bound on the weight
ensures absolute convergence for unit-bounded modes. The right-hand side
charges the actual weighted mass, with no conversion to an unweighted budget. -/
theorem weighted_price_iff (hc : ∀ i, Continuous (φ i))
    (hφ : ∀ i x, x ∈ uIcc l r → |φ i x| ≤ 1) (hw : ∀ i, 1 ≤ w i)
    (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ i ≥ N, |moment l r φ i| ≤ C * w i) ↔
    ∀ (a : ℕ → ℝ) (m : ℝ), HasSum (fun n => |a (n+N)| * w (n+N)) m →
      |(∫ x in l..r, read φ a x) - ∑ i ∈ Finset.range N, a i * moment l r φ i| ≤ m * C := by
  let : PosWeight w := ⟨fun i => zero_lt_one.trans_le (hw i)⟩
  have hcol (i : ℕ) : ‖moment l r φ i‖ ≤ |r-l| * w i := by
    rw [mul_comm]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Real.norm_eq_abs]
    exact (hφ i x (uIoc_subset_uIcc hx)).trans (hw i)
  let F := ofColumns hcol
  have eval (x : Space w) : F x = ∫ t in l..r, read φ (toRealSeq x) t := by
    have ha : Summable (fun i => |toRealSeq x i|) := by
      simp only [← Real.norm_eq_abs]
      exact summable_norm_toRealSeq (by simpa using hw) x
    refine HasSum.unique ?_ (analyze hc hφ ha).2.2
    refine (hasSum_single_mapCLM F x).congr_fun ?_
    intro i
    rw [single_smul i (toRealSeq x i), map_smul, smul_eq_mul]
    exact congrArg (toRealSeq x i * ·) (ofColumns_atom hcol i).symm
  have test := observation_le_iff (Finset.range N) F hC
  simp only [F, ofColumns_atom, Real.norm_eq_abs, smul_eq_mul, Finset.mem_range, not_lt] at test
  rw [test]
  constructor
  · intro h a m hm
    have ha : WeightedLp.MemL1v w a := by
      apply (summable_nat_add_iff N).mp
      simpa only [Real.norm_eq_abs] using hm.summable
    let x := WeightedLp.ofRaw a ha
    have tail := hm.unique (hasSum_tailProj_range N x)
    rw [tail, mul_comm, show a = toRealSeq x from rfl, ← eval]
    exact h x
  · intro h x
    have hx := h (toRealSeq x) _ (hasSum_tailProj_range N x)
    rw [← eval, mul_comm _ C] at hx
    exact hx

end RadiiPolynomial.SeriesIntegral
