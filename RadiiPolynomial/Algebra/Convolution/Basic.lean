import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Discrete convolution over monoids

The discrete convolution of functions on a monoid `M` is provided by Mathlib's
`Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution`. The value of `f ⋆[L] g` at `x` is
the unconditional sum of `L (f a) (g b)` over the multiplication fiber
`DiscreteConvolution.mulFiber x = {(a, b) | a * b = x}`, and the ring convolution `f ⋆ᵣ g`
combines the values by multiplication. The additive-index versions `addFiber`, `⋆₊[L]` and `⋆ᵣ₊`
sum over the fibers of addition. This file imports that module and adds one construction that
needs inverses in the index, and the coordinate formula of the additive-index ring convolution
over a commutative group.

## Main definitions

* `RadiiPolynomial.DiscreteConvolution.mulFiberEquiv x`: for a group `M`, the fiber
  `mulFiber x` is parametrized by its second coordinate, `i ↦ (x / i, i)`.
* `RadiiPolynomial.DiscreteConvolution.addFiberEquiv x`: for an additive group, the fiber
  `addFiber x` is parametrized by `i ↦ (x - i, i)`.

## Main results

* `RadiiPolynomial.DiscreteConvolution.addRingConvolution_apply_sub`: on an additive commutative
  group index, `(f ⋆ᵣ₊ g) n = ∑' j, f j * g (n - j)`.

## Implementation notes

The library's extensions of the convolution API live in the namespace
`RadiiPolynomial.DiscreteConvolution`, apart from Mathlib's namespace `DiscreteConvolution`.
The few Mathlib names used below are opened by name, outside any namespace; they resolve to the
Mathlib constants because no declaration under `RadiiPolynomial` carries these short names.
-/

open scoped DiscreteConvolution
open DiscreteConvolution (mulFiber mem_mulFiber addRingConvolution_apply)

namespace RadiiPolynomial.DiscreteConvolution

variable {M : Type*}

/-! ### Fibers over a group index -/

/-- For a group index, the fiber of multiplication at `x` is parametrized by its second
coordinate: `i ↦ (x / i, i)`. -/
@[to_additive /-- For an additive group index, the fiber of addition at `x` is parametrized by
its second coordinate: `i ↦ (x - i, i)`. -/]
def mulFiberEquiv [Group M] (x : M) : M ≃ mulFiber x where
  toFun i := ⟨(x / i, i), mem_mulFiber.mpr (div_mul_cancel x i)⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨a, b⟩, hab⟩ =>
    Subtype.ext (show (x / b, b) = (a, b) by
      rw [div_eq_iff_eq_mul.mpr (mem_mulFiber.mp hab).symm])

/-! ### Coordinates over a commutative group index -/

/-- **The coordinates of the additive-index ring convolution** over an additive commutative group:
the fiber sum is the sum over the first coordinate, `(f ⋆ᵣ₊ g) n = ∑' j, f j * g (n - j)` (the
fiber reindexed by `j ↦ (j, n - j)`; no summability, no commutativity of the coefficients).
The theorem is not `simp`: `rw` or `simp only` with it (after `convCoeff` on the bilateral carrier)
reaches the subtraction-indexed sum, while plain `simp` rewrites `⋆ᵣ₊` to the addition-fiber sum
first, through Mathlib's simp lemma `addRingConvolution_apply`. -/
theorem addRingConvolution_apply_sub {R : Type*} [AddCommGroup M] [NonUnitalNonAssocSemiring R]
    [TopologicalSpace R] (f g : M → R) (n : M) : (f ⋆ᵣ₊ g) n = ∑' j, f j * g (n - j) := by
  rw [addRingConvolution_apply, ← ((Equiv.subLeft n).trans (addFiberEquiv n)).tsum_eq]
  exact tsum_congr fun j => by
    show f (n - (n - j)) * g (n - j) = f j * g (n - j)
    rw [sub_sub_cancel]

end RadiiPolynomial.DiscreteConvolution
