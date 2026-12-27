import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# A bound of the coefficients of a ring convolution, and its sum

`DiscreteConvolution.norm_ringConvolution_le_of_norm_le_mul` and its additive-index image
`DiscreteConvolution.norm_addRingConvolution_le_of_norm_le_mul` use nonnegative summable `b`, `c`.
If `‖f i‖ ≤ w i * b i`, `‖g i‖ ≤ w i * c i` and `w i * w j ≤ w (i + j)`, then
`‖(f ⋆ᵣ₊ g) k‖ ≤ w k * (b ⋆ᵣ₊ c) k`. The same pair of majorants can serve at every time when
the hypotheses hold with `w i = exp (-t |i|)` for each `t ≥ 0`.

The weight inequality reverses the one for an `ℓ¹` algebra. The values use Mathlib's totalized
`tsum`. The norms of `f i * g j` are summable on each fiber and, for complete coefficients,
the fiber series converges. For the sum over all outputs `k`, if the input norms `‖f i‖` and
`‖g i‖` are themselves summable, `DiscreteConvolution.summable_norm_addRingConvolution` in
`Analysis/Norm/InfiniteSum` gives summability of the output norms, and, for complete coefficients,
`DiscreteConvolution.hasSum_ringConvolution` and its additive-index image
`DiscreteConvolution.hasSum_addRingConvolution` below give the sum of the outputs: the product of
the two sums.
-/

namespace RadiiPolynomial.DiscreteConvolution

open _root_.DiscreteConvolution (mulFiber mem_mulFiber ringConvolution ringConvolution_apply)

/-- **Majorants of a ring convolution with a weight outside**: on a monoid index, with coefficients
in a nonunital seminormed ring, `‖f i‖ ≤ w i * b i`, `‖g i‖ ≤ w i * c i` and
`w i * w j ≤ w (i * j)` give `‖(f ⋆ᵣ g) k‖ ≤ w k * (b ⋆ᵣ c) k`, for nonnegative summable `b`, `c`.
No sign is asked of `w`. -/
@[to_additive (dont_translate := R) norm_addRingConvolution_le_of_norm_le_mul
  /-- **Majorants of an additive-index ring convolution with a weight outside**: on an additive
  monoid index, with coefficients in a nonunital seminormed ring, `‖f i‖ ≤ w i * b i`,
  `‖g i‖ ≤ w i * c i` and `w i * w j ≤ w (i + j)` give `‖(f ⋆ᵣ₊ g) k‖ ≤ w k * (b ⋆ᵣ₊ c) k`, for
  nonnegative summable `b`, `c`. No sign is asked of `w`. -/]
theorem norm_ringConvolution_le_of_norm_le_mul {M R : Type*} [Monoid M] [NonUnitalSeminormedRing R]
    {w b c : M → ℝ} {f g : M → R} (hw : ∀ i j, w i * w j ≤ w (i * j))
    (hf : ∀ i, ‖f i‖ ≤ w i * b i) (hg : ∀ i, ‖g i‖ ≤ w i * c i)
    (hb0 : ∀ i, 0 ≤ b i) (hc0 : ∀ i, 0 ≤ c i) (hb : Summable b) (hc : Summable c) (k : M) :
    ‖ringConvolution f g k‖ ≤ w k * ringConvolution b c k := by
  have hs : Summable fun p : mulFiber k => b p.1.1 * c p.1.2 :=
    (hb.mul_of_nonneg hc hb0 hc0).comp_injective Subtype.val_injective
  rw [ringConvolution_apply, ringConvolution_apply, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hs.mul_left _).hasSum fun p => ?_
  refine (norm_mul_le _ _).trans ((mul_le_mul (hf _) (hg _) (norm_nonneg _)
    ((norm_nonneg _).trans (hf _))).trans ?_)
  rw [mul_mul_mul_comm]
  have e : p.1.1 * p.1.2 = k := mem_mulFiber.1 p.2
  exact mul_le_mul_of_nonneg_right ((hw _ _).trans_eq (by rw [e])) (mul_nonneg (hb0 _) (hc0 _))

/-- **The sum of a ring convolution**: on a monoid index, with coefficients in a complete nonunital
normed ring, `∑ ‖f m‖ < ∞` and `∑ ‖g m‖ < ∞` give `∑ (f ⋆ᵣ g) m = (∑ f m) * (∑ g m)`, with
convergence of the left side. The fibers `{(a, b) | a * b = m}` may be infinite.

The argument is Mathlib's fiberwise regrouping of an unconditional sum (`HasSum.tsum_fiberwise`)
for the map `(a, b) ↦ a * b`. For complex coefficients on a commutative index the same value also
comes from the character `lpOneAlg.charEval` of the weighted `ℓ¹` algebra, at the unit weight; no
sequence space is used here. `summable_norm_ringConvolution` in `Analysis/Norm/InfiniteSum` gives
the summability of the norms of the outputs. -/
@[to_additive (dont_translate := R) hasSum_addRingConvolution
  /-- **The sum of an additive-index ring convolution**: on an additive monoid index, with
  coefficients in a complete nonunital normed ring, `∑ ‖f m‖ < ∞` and `∑ ‖g m‖ < ∞` give
  `∑ (f ⋆ᵣ₊ g) m = (∑ f m) * (∑ g m)`, with convergence of the left side. The fibers
  `{(a, b) | a + b = m}` may be infinite, as on `ℤ`. The argument is Mathlib's
  `HasSum.tsum_fiberwise`; for complex coefficients on a commutative index the character
  `lpOneAlg.charEval` of the weighted `ℓ¹` algebra gives the same value. -/]
theorem hasSum_ringConvolution {M R : Type*} [Monoid M] [NonUnitalNormedRing R] [CompleteSpace R]
    {f g : M → R} (hf : Summable fun m => ‖f m‖) (hg : Summable fun m => ‖g m‖) :
    HasSum (ringConvolution f g) ((∑' m, f m) * ∑' m, g m) := by
  have hs : Summable fun p : M × M => f p.1 * g p.2 :=
    .of_norm_bounded (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) fun _ => norm_nonneg _)
      fun _ => norm_mul_le _ _
  refine ((hf.of_norm.hasSum.mul hg.of_norm.hasSum hs).tsum_fiberwise
    fun p : M × M => p.1 * p.2).congr_fun fun m => ?_
  have e : mulFiber m = (fun p : M × M => p.1 * p.2) ⁻¹' {m} := Set.ext fun _ => mem_mulFiber
  rw [ringConvolution_apply, e]

end RadiiPolynomial.DiscreteConvolution
