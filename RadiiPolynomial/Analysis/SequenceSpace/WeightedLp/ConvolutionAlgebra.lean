import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Convolution

/-!
# The convolution algebra of a row-bounded weighted ℓᵖ space

Let `X = WeightedLp M E p` be framed by `[FiberTrivialization 𝕜 M E]` with derived weight
`m = FiberTrivialization.weight`, let `q` be the Hölder conjugate of `p`, and let
`h : RowBound m q K` be a row bound. The convolution product `convCLM h` of `Convolution.lean`
satisfies `‖x ⋆ y‖ ≤ K ‖x‖ ‖y‖`, so the rescaled norm `K ‖·‖` is submultiplicative:
`K ‖x ⋆ y‖ ≤ (K ‖x‖) (K ‖y‖)`. This is the classical renorming of a product with constant: if
`‖a b‖ ≤ C ‖a‖ ‖b‖`, then `C ‖·‖` is an equivalent algebra norm (H. G. Dales, *Banach Algebras
and Automatic Continuity*, LMS Monographs 24, Oxford University Press, 2000, §2.1, (2.1.1)). The
type `ConvolutionAlgebra E p h` is a copy of `X` with this norm and the multiplication `⋆`:

* it is a normed space over every normed field acting on `X`, complete when `X` is complete;
* for `p ≠ ∞` (`[Fact (p ≠ ∞)]`) it is a ring with unit the atom `single 0 1`, commutative over
  a commutative index, a normed ring and a normed algebra over every normed field `R` with
  `[NormedAlgebra R 𝕜]` acting on `X` through `𝕜` (`R = 𝕜`, and `R = ℝ` for a complex frame);
* the unit has norm `‖1‖ = K m₀`, in general different from `1`.

The coordinates `coeff a` of an element are those of its state; they are additive
(`coeff_add`, `coeff_sum`). The continuous linear equivalence
`toRing h : X ≃L[𝕜] ConvolutionAlgebra E p h` keeps the coordinates (`coeff_toRing`), scales the norm by `K` (`norm_toRing`), carries `convCLM h` to the
multiplication (`toRing_mul`) and `single 0 1` to the unit (`toRing_single_zero_one`), and carries
the closed ball of radius `r` about `x₀` onto the closed ball of radius `K r` about `toRing h x₀`
(`toRing_mem_closedBall_iff`, `toRing_symm_mem_closedBall_iff`).

## Design

The physical space `X` keeps its norm and carries no multiplication: no `Mul` or `NormedRing`
instance is installed on `WeightedLp`, and the multiplication lives on the separate one-field
structure `ConvolutionAlgebra E p h`. Its instances are built on the structure itself, so no
instance search passes through an instance of `X` except the module structures, transported
along `toLp`. The type is indexed by the row bound `h`, a proposition, so it depends only on
`(E, p, q, K)` and carries one multiplication. The scale is positive with no further hypothesis:
the row at `0` contains the pair `(0, 0)` with ratio `m₀⁻¹ ≠ 0`, so a row bound has `K > 0`
(`RowBound.pos`); for `K = 0` there is no row bound, and `0 · ‖·‖` would not be a norm. The ring
axioms use `convCLM_assoc`, proved for `p ≠ ∞` from the atoms by density; that is the scope of
this construction, not a property of `p = ∞`.
-/

open scoped ENNReal NNReal DiscreteConvolution
open Metric

noncomputable section

namespace RadiiPolynomial.WeightedLp

/-! ### The carrier -/

section Carrier

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddMonoid M] (E : M → Type*)
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  (p : ℝ≥0∞) {q : ℝ≥0∞} {K : ℝ}

/-- **The convolution algebra** of a row bound `h : RowBound m q K` of the frame weight: a copy
of `WeightedLp M E p` with the rescaled norm `K ‖·‖` and the multiplication `convCLM h`. -/
@[ext]
structure ConvolutionAlgebra (h : RowBound (FiberTrivialization.weight (E := E)) q K) where
  /-- The element of the convolution algebra with the given state. -/
  ofLp ::
  /-- The state of an element of the convolution algebra. -/
  toLp : WeightedLp M E p

end Carrier

namespace ConvolutionAlgebra

section Module

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddMonoid M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} {q : ℝ≥0∞} {K : ℝ} {h : RowBound (FiberTrivialization.weight (E := E)) q K}

/-- `toLp` and `ofLp` as an equivalence. -/
def equivLp : ConvolutionAlgebra E p h ≃ WeightedLp M E p where
  toFun := toLp
  invFun := ofLp
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (ConvolutionAlgebra E p h) := equivLp.addCommGroup

@[simp] theorem toLp_zero : (0 : ConvolutionAlgebra E p h).toLp = 0 := rfl

@[simp] theorem toLp_add (a b : ConvolutionAlgebra E p h) : (a + b).toLp = a.toLp + b.toLp := rfl

@[simp] theorem toLp_neg (a : ConvolutionAlgebra E p h) : (-a).toLp = -a.toLp := rfl

@[simp] theorem toLp_sub (a b : ConvolutionAlgebra E p h) : (a - b).toLp = a.toLp - b.toLp := rfl

/-- `toLp` as an additive equivalence. -/
def addEquivLp : ConvolutionAlgebra E p h ≃+ WeightedLp M E p where
  __ := equivLp
  map_add' _ _ := rfl

/-- Every module structure of the state space, transported along `toLp`. -/
instance {R : Type*} [Semiring R] [Module R (WeightedLp M E p)] :
    Module R (ConvolutionAlgebra E p h) :=
  addEquivLp.module R

@[simp] theorem toLp_smul {R : Type*} [Semiring R] [Module R (WeightedLp M E p)] (c : R)
    (a : ConvolutionAlgebra E p h) : (c • a).toLp = c • a.toLp := rfl

instance {R R' : Type*} [Semiring R] [Semiring R'] [SMul R R'] [Module R (WeightedLp M E p)]
    [Module R' (WeightedLp M E p)] [IsScalarTower R R' (WeightedLp M E p)] :
    IsScalarTower R R' (ConvolutionAlgebra E p h) :=
  ⟨fun r s a => congrArg ofLp (smul_assoc r s a.toLp)⟩

/-- The scalar coordinates of an element: those of its state in the chosen frame. -/
def coeff (a : ConvolutionAlgebra E p h) : M → 𝕜 := WeightedLp.coeff a.toLp

/-- Extensionality through the coordinates. -/
theorem ext_coeff {a b : ConvolutionAlgebra E p h} (hab : coeff a = coeff b) : a = b :=
  ConvolutionAlgebra.ext (WeightedLp.ext_coeff hab)

/-- The coordinates are additive: `coeff (a + b) = coeff a + coeff b`. -/
theorem coeff_add (a b : ConvolutionAlgebra E p h) : coeff (a + b) = coeff a + coeff b :=
  WeightedLp.coeff_add a.toLp b.toLp

/-- The coordinates of a finite sum: `coeff (∑ i ∈ s, a i) = ∑ i ∈ s, coeff (a i)`. -/
theorem coeff_sum {ι : Type*} (s : Finset ι) (a : ι → ConvolutionAlgebra E p h) :
    coeff (∑ i ∈ s, a i) = ∑ i ∈ s, coeff (a i) :=
  map_sum (AddMonoidHom.mk' (fun a : ConvolutionAlgebra E p h => coeff a) coeff_add) a s

variable [DecidableEq M]

instance : One (ConvolutionAlgebra E p h) := ⟨ofLp (single 0 1)⟩

@[simp] theorem toLp_one : (1 : ConvolutionAlgebra E p h).toLp = single 0 1 := rfl

/-- The coordinates of the unit: `coeff 1 = Pi.single 0 1`. -/
theorem coeff_one : coeff (1 : ConvolutionAlgebra E p h) = Pi.single 0 1 := coeff_single 0 1

instance : Nontrivial (ConvolutionAlgebra E p h) :=
  ⟨⟨1, 0, fun h1 => single_ne_zero (E := E) (p := p) (m := 0) one_ne_zero
    (congrArg toLp h1)⟩⟩

end Module

/-! ### The rescaled norm and the transport -/

section Normed

variable {𝕜 : Type*} [NormedField 𝕜] {M : Type*} [AddMonoid M] {E : M → Type*}
  [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} {K : ℝ}
  {h : RowBound (FiberTrivialization.weight (E := E)) q K}

/-- The rescaled norm `‖a‖ = K ‖a.toLp‖`. -/
instance : NormedAddCommGroup (ConvolutionAlgebra E p h) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun a => K * ‖a.toLp‖
      map_zero' := by rw [toLp_zero, norm_zero, mul_zero]
      add_le' := fun a b => by
        rw [toLp_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h.nonneg
      neg' := fun a => by rw [toLp_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun a ha => ConvolutionAlgebra.ext <| norm_eq_zero.1 <|
        (mul_eq_zero.1 ha).resolve_left (h.pos (FiberTrivialization.weight_ne_zero 0)).ne' }

theorem norm_def (a : ConvolutionAlgebra E p h) : ‖a‖ = K * ‖a.toLp‖ := rfl

/-- The normed spaces of the state space, transported along `toLp`. -/
instance {R : Type*} [NormedField R] [NormedSpace R (WeightedLp M E p)] :
    NormedSpace R (ConvolutionAlgebra E p h) where
  norm_smul_le c a := by rw [norm_def, norm_def, toLp_smul, norm_smul, mul_left_comm]

variable (h) in
/-- **The transport** `X ≃L[𝕜] ConvolutionAlgebra E p h`: the identity on states, with norm
factor `K` and inverse norm factor `K⁻¹`. -/
def toRing : WeightedLp M E p ≃L[𝕜] ConvolutionAlgebra E p h :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := ofLp
      invFun := toLp
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
    K K⁻¹ (fun _ => le_rfl)
    (fun _ => (inv_mul_cancel_left₀ (h.pos (FiberTrivialization.weight_ne_zero 0)).ne' _).ge)

@[simp] theorem toLp_toRing (x : WeightedLp M E p) : (toRing h x).toLp = x := rfl

@[simp] theorem toRing_symm_apply (a : ConvolutionAlgebra E p h) :
    (toRing h).symm a = a.toLp := rfl

/-- **The transport keeps the coordinates**: `coeff (toRing h x) = WeightedLp.coeff x`. -/
theorem coeff_toRing (x : WeightedLp M E p) : coeff (toRing h x) = WeightedLp.coeff x := rfl

/-- **The norm factor**: `‖toRing h x‖ = K ‖x‖`. -/
theorem norm_toRing (x : WeightedLp M E p) : ‖toRing h x‖ = K * ‖x‖ := rfl

/-- **The distance factor**: `dist (toRing h x) (toRing h y) = K dist x y`. -/
theorem dist_toRing (x y : WeightedLp M E p) :
    dist (toRing h x) (toRing h y) = K * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_toRing]

/-- **Transport of balls, forward**: `toRing h x` lies in the closed ball of radius `K r` about
`toRing h x₀` iff `x` lies in the closed ball of radius `r` about `x₀`. -/
theorem toRing_mem_closedBall_iff {x x₀ : WeightedLp M E p} {r : ℝ} :
    toRing h x ∈ closedBall (toRing h x₀) (K * r) ↔ x ∈ closedBall x₀ r := by
  have hK := h.pos (FiberTrivialization.weight_ne_zero 0)
  rw [mem_closedBall, mem_closedBall, dist_toRing]
  exact ⟨fun hle => le_of_mul_le_mul_left hle hK, fun hle => mul_le_mul_of_nonneg_left hle hK.le⟩

/-- **Transport of balls, backward**: `(toRing h).symm a` lies in the closed ball of radius `r`
about `x₀` iff `a` lies in the closed ball of radius `K r` about `toRing h x₀`. -/
theorem toRing_symm_mem_closedBall_iff {a : ConvolutionAlgebra E p h} {x₀ : WeightedLp M E p}
    {r : ℝ} : (toRing h).symm a ∈ closedBall x₀ r ↔ a ∈ closedBall (toRing h x₀) (K * r) := by
  rw [← toRing_mem_closedBall_iff, ContinuousLinearEquiv.apply_symm_apply]

/-- Completeness is inherited from the state space. -/
instance [CompleteSpace (WeightedLp M E p)] : CompleteSpace (ConvolutionAlgebra E p h) :=
  (completeSpace_congr (e := (toRing (p := p) h).toLinearEquiv.toEquiv)
    (toRing (p := p) h).isUniformEmbedding).1 ‹_›

variable [DecidableEq M]

/-- The unit atom is carried to the unit: `toRing h (single 0 1) = 1`. -/
theorem toRing_single_zero_one : toRing (p := p) h (single 0 1) = 1 := rfl

/-- **The norm of the unit**: `‖1‖ = K m₀`. -/
protected theorem norm_one :
    ‖(1 : ConvolutionAlgebra E p h)‖ = K * FiberTrivialization.weight (E := E) 0 := by
  rw [norm_def, toLp_one, norm_single, norm_one, one_mul]

end Normed

/-! ### The multiplication -/

section Mul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {M : Type*} [AddMonoid M]
  {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [p.HolderConjugate q]
  {K : ℝ} {h : RowBound (FiberTrivialization.weight (E := E)) q K}

/-- The multiplication is the row-bounded convolution of the states. -/
instance : Mul (ConvolutionAlgebra E p h) := ⟨fun a b => ofLp (convCLM h a.toLp b.toLp)⟩

@[simp] theorem toLp_mul (a b : ConvolutionAlgebra E p h) :
    (a * b).toLp = convCLM h a.toLp b.toLp := rfl

/-- The coordinates of a product are the convolution of the coordinates. -/
theorem coeff_mul (a b : ConvolutionAlgebra E p h) : coeff (a * b) = coeff a ⋆ᵣ₊ coeff b :=
  coeff_convCLM h a.toLp b.toLp

/-- **The transport is multiplicative**: `toRing h (convCLM h x y) = toRing h x * toRing h y`. -/
theorem toRing_mul (x y : WeightedLp M E p) :
    toRing h (convCLM h x y) = toRing h x * toRing h y := rfl

/-- The inverse transport carries the multiplication to `convCLM h`. -/
theorem toRing_symm_mul (a b : ConvolutionAlgebra E p h) :
    (toRing h).symm (a * b) = convCLM h ((toRing h).symm a) ((toRing h).symm b) := rfl

/-- The rescaled norm is submultiplicative: `‖a * b‖ ≤ ‖a‖ ‖b‖`. -/
private theorem norm_mul_le' (a b : ConvolutionAlgebra E p h) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  simp only [norm_def, toLp_mul]
  refine (mul_le_mul_of_nonneg_left (norm_convCLM_apply_le h _ _) h.nonneg).trans_eq ?_
  ring

variable [DecidableEq M] [Fact (p ≠ ∞)]

/-- **The ring** (`p ≠ ∞`): associativity is `convCLM_assoc`, the unit is `single 0 1`. -/
instance instRing : Ring (ConvolutionAlgebra E p h) where
  mul_assoc a b c := ConvolutionAlgebra.ext (convCLM_assoc h Fact.out a.toLp b.toLp c.toLp)
  one_mul a := ConvolutionAlgebra.ext (convCLM_unit_left h a.toLp)
  mul_one a := ConvolutionAlgebra.ext (convCLM_unit_right h a.toLp)
  left_distrib a b c := ConvolutionAlgebra.ext (map_add (convCLM h a.toLp) b.toLp c.toLp)
  right_distrib a b c := ConvolutionAlgebra.ext <| by
    simp only [toLp_mul, toLp_add, map_add, add_apply]
  zero_mul a := ConvolutionAlgebra.ext <| by
    simp only [toLp_mul, toLp_zero, map_zero, zero_apply]
  mul_zero a := ConvolutionAlgebra.ext (map_zero (convCLM h a.toLp))

instance : NormedRing (ConvolutionAlgebra E p h) :=
  { (inferInstance : NormedAddCommGroup (ConvolutionAlgebra E p h)), instRing with
    norm_mul_le := norm_mul_le' }

/-- **The normed algebra** over every normed field `R` acting on the states through `𝕜`. -/
instance instNormedAlgebra {R : Type*} [NormedField R] [NormedAlgebra R 𝕜]
    [NormedSpace R (WeightedLp M E p)] [IsScalarTower R 𝕜 (WeightedLp M E p)] :
    NormedAlgebra R (ConvolutionAlgebra E p h) where
  __ := Algebra.ofModule
    (fun r a b => ConvolutionAlgebra.ext <| by
      simp only [toLp_mul, toLp_smul]
      rw [← algebraMap_smul 𝕜 r a.toLp, ← algebraMap_smul 𝕜 r (convCLM h a.toLp b.toLp),
        map_smul, smul_apply])
    (fun r a b => ConvolutionAlgebra.ext <| by
      simp only [toLp_mul, toLp_smul]
      rw [← algebraMap_smul 𝕜 r b.toLp, ← algebraMap_smul 𝕜 r (convCLM h a.toLp b.toLp),
        map_smul])
  norm_smul_le := norm_smul_le

end Mul

section Commutative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {M : Type*}
  [AddCommMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [FiberTrivialization 𝕜 M E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [p.HolderConjugate q]
  {K : ℝ} {h : RowBound (FiberTrivialization.weight (E := E)) q K} [DecidableEq M]
  [Fact (p ≠ ∞)]

/-- **The commutative normed ring** over a commutative index (`convCLM_comm`). -/
instance : NormedCommRing (ConvolutionAlgebra E p h) :=
  { (inferInstance : NormedRing (ConvolutionAlgebra E p h)) with
    mul_comm := fun a b => ConvolutionAlgebra.ext (convCLM_comm h a.toLp b.toLp) }

end Commutative

end ConvolutionAlgebra

end RadiiPolynomial.WeightedLp

end
