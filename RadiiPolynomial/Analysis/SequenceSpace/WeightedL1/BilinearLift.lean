import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.LinearLift
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Bilinear lifts from two weighted ℓ¹ spaces

A family of values on pairs of atoms, `cols : I → J → G` with
`‖cols i j‖ ≤ C · ω_i · ω_j`, induces the bounded bilinear map `liftBilinear cols C hC hcols`
out of two weighted ℓ¹ spaces, with its atom computation (`liftBilinear_single`) and its
operator-norm bound (`norm_liftBilinear_le`). The two index types and the two fibre families
may differ, and neither index carries an operation: the product of a coefficient algebra
whose atoms multiply by a table is such a lift.

A bounded bilinear map is determined by its values on pairs of unit singles (`bilinear_ext`).
`map_mul_of_single` is the consequence a caller reads: a bounded linear map into a normed
algebra that carries a bounded bilinear product to the multiplication on pairs of atoms
carries it to the multiplication on all inputs.
-/

noncomputable section

namespace RadiiPolynomial
namespace lpOneAlg

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {I J : Type*} {E : I → Type*} {F : J → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
variable [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace 𝕜 (F j)]
variable [FiberTrivialization 𝕜 I E] [FiberTrivialization 𝕜 J F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

section Lift

variable [CompleteSpace G]

/-- **The bilinear lift.** A family of atom-pair values `cols : I → J → G` dominated by the
product of the weights, `‖cols i j‖ ≤ C · ω_i · ω_j`, induces a bounded bilinear map out of
the two weighted ℓ¹ spaces, by the linear lift (`liftCLM`) in each input. It sends each pair
of unit singles to its value (`liftBilinear_single`) and has norm at most `C`
(`norm_liftBilinear_le`). -/
def liftBilinear (cols : I → J → G) (C : ℝ) (hC : 0 ≤ C)
    (hcols : ∀ i j, ‖cols i j‖ ≤ C * FiberTrivialization.weight (E := E) i *
      FiberTrivialization.weight (E := F) j) :
    lpOneAlg I E →L[𝕜] lpOneAlg J F →L[𝕜] G :=
  liftCLM (fun i => liftCLM (cols i) _ (hcols i)) C fun i =>
    norm_liftCLM_le (cols i) (hcols i)
      (mul_nonneg hC (FiberTrivialization.weight_pos (E := E) i).le)

/-- The bilinear lift on a pair of unit singles is the value given on that pair. -/
@[simp] theorem liftBilinear_single [DecidableEq I] [DecidableEq J]
    (cols : I → J → G) (C : ℝ) (hC : 0 ≤ C)
    (hcols : ∀ i j, ‖cols i j‖ ≤ C * FiberTrivialization.weight (E := E) i *
      FiberTrivialization.weight (E := F) j) (i : I) (j : J) :
    liftBilinear cols C hC hcols (single i 1) (single j 1) = cols i j := by
  simp [liftBilinear]

/-- The bilinear lift has operator norm at most the constant of its atom-pair bound. -/
theorem norm_liftBilinear_le (cols : I → J → G) (C : ℝ) (hC : 0 ≤ C)
    (hcols : ∀ i j, ‖cols i j‖ ≤ C * FiberTrivialization.weight (E := E) i *
      FiberTrivialization.weight (E := F) j) :
    ‖liftBilinear cols C hC hcols‖ ≤ C :=
  norm_liftCLM_le _ _ hC

end Lift

/-- **Determination on pairs of atoms.** Two bounded bilinear maps out of two weighted ℓ¹
spaces that agree on every pair of unit singles are equal: `continuousLinearMap_ext` in
each input. The target need not be complete. -/
theorem bilinear_ext [DecidableEq I] [DecidableEq J]
    {B D : lpOneAlg I E →L[𝕜] lpOneAlg J F →L[𝕜] G}
    (h : ∀ i j, B (single i 1) (single j 1) = D (single i 1) (single j 1)) :
    B = D :=
  continuousLinearMap_ext fun i => continuousLinearMap_ext (h i)

/-- **From pairs of atoms to all inputs.** Let `B` be any bounded bilinear map on a weighted
ℓ¹ space with values in that space, and let `L` be a bounded linear map into a normed
algebra `R`. If `L (B e_i e_j) = L e_i * L e_j` on every pair of unit singles, then
`L (B x y) = L x * L y` for all `x` and `y`. Nothing is asked of `B` beyond boundedness:
no associativity, no unit and no commutativity, and `B` need not be the multiplication of a
ring structure on the space. The identity on pairs of atoms is the caller's proof.

For the monoid product, `liftCLM_mul` proves this statement directly and over a `NormedField`. -/
theorem map_mul_of_single [DecidableEq I] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
    (B : lpOneAlg I E →L[𝕜] lpOneAlg I E →L[𝕜] lpOneAlg I E)
    (L : lpOneAlg I E →L[𝕜] R)
    (h : ∀ i j, L (B (single i 1) (single j 1)) = L (single i 1) * L (single j 1))
    (x y : lpOneAlg I E) :
    L (B x y) = L x * L y := by
  let lhs := (L.postcomp (lpOneAlg I E)).comp B
  let rhs := (ContinuousLinearMap.mul 𝕜 R).bilinearComp L L
  have e : lhs = rhs := bilinear_ext h
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

end lpOneAlg
end RadiiPolynomial
