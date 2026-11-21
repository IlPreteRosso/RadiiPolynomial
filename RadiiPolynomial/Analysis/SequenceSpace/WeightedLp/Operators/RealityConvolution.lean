import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.Reality
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Convolution

/-!
# Conjugate reflection, raw convolution and the row-bounded product

On a commutative index `M` and `X = WeightedLp M (WeightedScalar ℂ w) p` with
`hw : ∀ n, w (-n) = w n`, the conjugate reflection `conjReflL hw` of `Operators/Reality.lean`
commutes with the row-bounded product `convCLM` of `WeightedLp/Convolution.lean`:
`K (x ⋆ y) = K x ⋆ K y` (`conjReflL_convCLM`).

The raw identity `DiscreteConvolution.conj_addRingConvolution_neg` behind this compatibility
holds on arbitrary complex coefficient families, without summability or a row bound. It stays
in this module to keep the complex-scalar dependency out of the algebraic convolution modules.
The completed product on `X` needs a row bound at the Hölder conjugate of `p` and an additive
commutative index. The carrier faces (involution, isometry, fixed points, the real subspace, the
restriction and the diagonal, projection and finite-matrix commutations) stay in `Reality`, which
does not import the convolution; this module joins the two.
-/

open scoped ENNReal NNReal

noncomputable section

namespace RadiiPolynomial.DiscreteConvolution

/-- Raw convolution commutes with conjugate reflection, including nonsummable inputs. -/
theorem conj_addRingConvolution_neg {M : Type*} [AddCommGroup M] (a b : M → ℂ) (n : M) :
    (starRingEnd ℂ) (DiscreteConvolution.addRingConvolution a b (-n)) =
      DiscreteConvolution.addRingConvolution
        (fun k => (starRingEnd ℂ) (a (-k)))
        (fun k => (starRingEnd ℂ) (b (-k))) n := by
  rw [DiscreteConvolution.addRingConvolution_apply,
    DiscreteConvolution.addRingConvolution_apply,
    ← (DiscreteConvolution.addFiberEquiv (-n)).tsum_eq,
    ← (DiscreteConvolution.addFiberEquiv n).tsum_eq, Complex.conj_tsum,
    ← (Equiv.neg M).tsum_eq, Equiv.neg_apply]
  exact tsum_congr fun i => by
    show (starRingEnd ℂ) (a (-n - -i) * b (-i)) =
      (starRingEnd ℂ) (a (-(n-i))) * (starRingEnd ℂ) (b (-i))
    rw [map_mul, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

end RadiiPolynomial.DiscreteConvolution

namespace RadiiPolynomial.WeightedLp

section Product

variable {M : Type*} [AddCommGroup M] {w : M → ℝ} [PosWeight w] (hw : ∀ n, w (-n) = w n)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [p.HolderConjugate q]

local notation "X" => WeightedLp M (WeightedScalar ℂ w) p

/-- On a commutative index the product commutes with `K`:
`K (x ⋆ y) = K x ⋆ K y`. Both fibre sums are reindexed over `M` (`addFiberEquiv`), the left one
also by `i ↦ -i`; no summability is needed. -/
theorem conjReflL_convCLM {K : ℝ}
    (h : RowBound (FiberTrivialization.weight (E := WeightedScalar ℂ w)) q K) (x y : X) :
    conjReflL hw (convCLM h x y) = convCLM h (conjReflL hw x) (conjReflL hw y) :=
  ext_coeff <| funext fun n => by
    rw [coeff_conjReflL, coeff_convCLM, coeff_convCLM,
      RadiiPolynomial.DiscreteConvolution.conj_addRingConvolution_neg]
    rfl

end Product

end RadiiPolynomial.WeightedLp

end
