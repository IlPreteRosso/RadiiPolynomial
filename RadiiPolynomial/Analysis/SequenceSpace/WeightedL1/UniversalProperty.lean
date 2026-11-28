import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Algebra
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.LinearLift

/-!
# The universal property of the weighted ℓ¹ convolution algebra

The algebra lift uses the weighted linear extension from `WeightedL1/LinearLift`.

For an additive index monoid, `single_mul_single`, `one_eq_single_zero` and `single_pow`
give the monoid computation rules. `mulLeftCLM` and `mulRightCLM` bundle one-sided
multiplication. A weight-dominated unital multiplicative family induces `liftAlgHom`,
with `liftAlgHom_single` and `norm_liftAlgHom_apply_le`. `continuousAlgHom_ext`,
`eq_liftAlgHom_of_atoms` and `exists_eq_liftAlgHom` give the corresponding determination
and reconstruction contracts. Their target-space and boundedness hypotheses are explicit
in the declarations.

Over an additive commutative index group with complete fibers and a symmetric weight
(`ω_(−m) ≤ ω_m` for every `m`, equivalently `ω_(−m) = ω_m`), the reflection
`refl hw : lpOneAlg M E →A[𝕜] lpOneAlg M E` is the algebra lift of `m ↦ e_(−m)`: `refl_single`,
the contraction `norm_refl_le`, the involution `refl_refl`, the coefficient face `toRealSeq_refl`
(`(refl x)_k = x_(−k)`) and, over `RCLike` scalars, the commutation `coeffConj_refl` with the
coefficient conjugation.

Over an additive commutative index monoid with complete fibers, an additive automorphism `e` of
the index that does not increase the weight (`he : ∀ m, ω_(e m) ≤ ω_m`) gives the index
automorphism `autMap e he : lpOneAlg M E →A[𝕜] lpOneAlg M E`, the algebra lift of `m ↦ e_(e m)`
at constant `1`, with its atom computation `autMap_single`. On an additive commutative index
group with a symmetric weight, `refl` is the case `e = AddEquiv.neg`: `autMap_neg_eq_refl`.
Consumed by the second-coordinate automorphism `autSnd` of the product carrier
(`WeightedL1/ProductCarrier`).
-/

open scoped BigOperators

noncomputable section

namespace RadiiPolynomial

open _root_.DiscreteConvolution RadiiPolynomial.DiscreteConvolution

namespace lpOneAlg

/-! ### Singles multiply

The multiplicative half of the universal property. Over an additive index
monoid the unit singles form a copy of the monoid inside the algebra:
`single i 1 * single j 1 = single (i + j) 1` and `1 = single 0 1`. -/

section SingleMul

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable [lpOneAlgConvCompat 𝕜 M E]

/-- Singles multiply by convolution of point masses:
`single i x * single j y = single (i+j) (x*y)`. -/
theorem single_mul_single (i j : M) (x y : 𝕜) :
    (single (E := E) i x) * single j y = single (i + j) (x * y) :=
  ext_toRealSeq <| by
    rw [toRealSeq_mul_fun, toRealSeq_single_eq_piSingle, toRealSeq_single_eq_piSingle,
      toRealSeq_single_eq_piSingle, single_addRingConvolution_single]

omit [lpOneAlgConvCompat 𝕜 M E] in
/-- The multiplicative unit is the single at index `0`. -/
theorem one_eq_single_zero : (1 : lpOneAlg M E) = single 0 (1 : 𝕜) := by
  apply ext_toRealSeq
  funext k
  rw [toRealSeq_single, congr_fun (toRealSeq_one_fun (E := E) (𝕜 := 𝕜)) k]
  simp [addDelta, Pi.single_apply]

/-- Powers of a unit single walk along the index monoid:
`(single a 1)ⁿ = single (n • a) 1`. -/
theorem single_pow (a : M) (n : ℕ) :
    (single (E := E) a (1 : 𝕜)) ^ n = single (n • a) 1 := by
  induction n with
  | zero => rw [pow_zero, zero_smul, one_eq_single_zero]
  | succ k ih => rw [pow_succ, ih, single_mul_single, one_mul, succ_nsmul]

end SingleMul

/-! ### One-sided multiplication operators -/

section MulCLM

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable [lpOneAlgConvCompat 𝕜 M E]

/-- Right multiplication `f ↦ f * g` as a continuous linear map (pointwise
bound `‖f * g‖ ≤ ‖g‖ * ‖f‖`). Built by `mkContinuous` rather than
`ContinuousLinearMap.mul`, which needs a nontrivially normed field. -/
def mulRightCLM (g : lpOneAlg M E) : lpOneAlg M E →L[𝕜] lpOneAlg M E :=
  LinearMap.mkContinuous
    { toFun := fun f => f * g
      map_add' := fun f₁ f₂ => add_mul f₁ f₂ g
      map_smul' := fun r f => smul_mul_assoc r f g }
    ‖g‖ (fun f => by rw [mul_comm ‖g‖ ‖f‖]; exact norm_mul_le f g)

@[simp] theorem mulRightCLM_apply (g f : lpOneAlg M E) :
    mulRightCLM (𝕜 := 𝕜) g f = f * g := rfl

/-- Left multiplication `g ↦ f * g` as a continuous linear map (pointwise
bound `‖f * g‖ ≤ ‖f‖ * ‖g‖`). -/
def mulLeftCLM (f : lpOneAlg M E) : lpOneAlg M E →L[𝕜] lpOneAlg M E :=
  LinearMap.mkContinuous
    { toFun := fun g => f * g
      map_add' := fun g₁ g₂ => mul_add f g₁ g₂
      map_smul' := fun r g => mul_smul_comm r f g }
    ‖f‖ (fun g => norm_mul_le f g)

@[simp] theorem mulLeftCLM_apply (f g : lpOneAlg M E) :
    mulLeftCLM (𝕜 := 𝕜) f g = f * g := rfl

end MulCLM

/-! ### The lift is multiplicative

When the column family `b : M → B` into a Banach algebra is a monoid map
(`b 0 = 1`, `b (m + n) = b m * b n`), the linear lift `liftCLM b C hb` is
unital and multiplicative. Multiplicativity is proved by consuming the
determination principle `continuousLinearMap_ext` twice, on the two readings
of `f * g` through one-sided multiplication operators — no rearrangement of
double series. -/

section LiftMul

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable [lpOneAlgConvCompat 𝕜 M E]
variable {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]

variable (b : M → B) (C : ℝ)
    (hb : ∀ m, ‖b m‖ ≤ C * FiberTrivialization.weight (E := E) m)

omit [lpOneAlgConvCompat 𝕜 M E] in
/-- The lift of a family with `b 0 = 1` is unital. -/
theorem liftCLM_one (hb0 : b 0 = 1) : liftCLM b C hb 1 = 1 := by
  rw [one_eq_single_zero, liftCLM_single, hb0, one_smul]

/-- **The lift of a monoid map is multiplicative.** Proved by consuming the
determination principle (`continuousLinearMap_ext`) twice. -/
theorem liftCLM_mul (hbmul : ∀ m n, b (m + n) = b m * b n) (f g : lpOneAlg M E) :
    liftCLM b C hb (f * g) = liftCLM b C hb f * liftCLM b C hb g := by
  have h1 n : liftCLM b C hb (f * single n 1) = liftCLM b C hb f * b n :=
    DFunLike.congr_fun (continuousLinearMap_ext (ψ₁ := (liftCLM b C hb).comp (mulRightCLM _))
      (ψ₂ := ⟨LinearMap.mulRight 𝕜 (b n) ∘ₗ (liftCLM b C hb).toLinearMap,
        (continuous_mul_const _).comp (liftCLM b C hb).continuous⟩)
      fun m => show liftCLM b C hb (single m 1 * single n 1) = liftCLM b C hb (single m 1) * b n
        by simp [single_mul_single, liftCLM_single, hbmul]) f
  exact DFunLike.congr_fun (continuousLinearMap_ext (ψ₁ := (liftCLM b C hb).comp (mulLeftCLM f))
    (ψ₂ := ⟨LinearMap.mulLeft 𝕜 (liftCLM b C hb f) ∘ₗ (liftCLM b C hb).toLinearMap,
      (continuous_const_mul _).comp (liftCLM b C hb).continuous⟩)
    fun n => show _ = liftCLM b C hb f * liftCLM b C hb (single n 1) by
      simpa [liftCLM_single] using h1 n) g

/-- **The algebra lift** (introduction face). A weight-dominated monoid map
`b : M → B` into a Banach algebra induces the continuous algebra
homomorphism `h ↦ ∑' m, toRealSeq h m • b m` out of the weighted ℓ¹ algebra;
it agrees pointwise with `liftCLM b C hb` (`liftAlgHom_apply`, by `rfl`), so every bound
on `liftCLM` transfers. -/
def liftAlgHom (hb0 : b 0 = 1) (hbmul : ∀ m n, b (m + n) = b m * b n) :
    lpOneAlg M E →A[𝕜] B where
  toAlgHom := AlgHom.ofLinearMap (liftCLM b C hb).toLinearMap
    (liftCLM_one b C hb hb0) (liftCLM_mul b C hb hbmul)
  cont := (liftCLM b C hb).continuous

variable (hb0 : b 0 = 1) (hbmul : ∀ m n, b (m + n) = b m * b n)

theorem liftAlgHom_apply (h : lpOneAlg M E) :
    liftAlgHom b C hb hb0 hbmul h = liftCLM b C hb h := rfl


/-- Computation face: the algebra lift sends the unit single at `m` to `b m`. -/
@[simp] theorem liftAlgHom_single (m : M) :
    liftAlgHom b C hb hb0 hbmul (single m 1) = b m := by
  rw [liftAlgHom_apply, liftCLM_single, one_smul]

/-- Pointwise norm bound for the algebra lift, valid for every `C`. -/
theorem norm_liftAlgHom_apply_le (h : lpOneAlg M E) :
    ‖liftAlgHom b C hb hb0 hbmul h‖ ≤ C * ‖h‖ :=
  norm_liftCLM_apply_le b C hb h

end LiftMul

/-! ### Uniqueness and completeness for continuous algebra homomorphisms -/

section AlgHomExt

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable [lpOneAlgConvCompat 𝕜 M E]
variable {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B]

/-- **Determination on the atoms** (uniqueness face): two continuous algebra
homomorphisms out of the weighted ℓ¹ algebra agreeing on the unit singles are
equal. Not an `@[ext]` lemma (agreement on singles is a proof obligation to
choose, not a default). -/
theorem continuousAlgHom_ext ⦃φ ψ : lpOneAlg M E →A[𝕜] B⦄
    (h : ∀ m, φ (single m 1) = ψ (single m 1)) : φ = ψ := by
  have hL : φ.toContinuousLinearMap = ψ.toContinuousLinearMap :=
    continuousLinearMap_ext fun m => h m
  exact ContinuousAlgHom.ext fun a => DFunLike.congr_fun hL a

/-- The atom family of a continuous algebra homomorphism is unital. -/
theorem continuousAlgHom_single_zero (φ : lpOneAlg M E →A[𝕜] B) :
    φ (single 0 (1 : 𝕜)) = 1 := by
  rw [← one_eq_single_zero, map_one]

/-- The atom family of a continuous algebra homomorphism is multiplicative. -/
theorem continuousAlgHom_single_add (φ : lpOneAlg M E →A[𝕜] B) (m n : M) :
    φ (single (m + n) (1 : 𝕜)) = φ (single m 1) * φ (single n 1) := by
  rw [← map_mul, single_mul_single, one_mul]

variable [CompleteSpace B]

/-- **Every continuous algebra homomorphism out of the algebra is an algebra
lift** (completeness face): a homomorphism whose atoms satisfy the weighted
bound is the lift of its atom family. -/
theorem eq_liftAlgHom_of_atoms (φ : lpOneAlg M E →A[𝕜] B) {C : ℝ}
    (hb : ∀ m, ‖φ (single m 1)‖
      ≤ C * FiberTrivialization.weight (E := E) m) :
    liftAlgHom (fun m => φ (single m 1)) C hb
      (continuousAlgHom_single_zero φ) (continuousAlgHom_single_add φ) = φ :=
  continuousAlgHom_ext fun m => by rw [liftAlgHom_single]

end AlgHomExt

section AlgHomOpNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {M : Type*} [AddMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable [lpOneAlgConvCompat 𝕜 M E]
variable {B : Type*} [NormedRing B] [NormedAlgebra 𝕜 B] [CompleteSpace B]

/-- Every continuous algebra homomorphism out of the algebra is the algebra
lift of its atom family at the operator norm of its underlying continuous
linear map (`ContinuousAlgHom` carries no norm of its own). -/
theorem exists_eq_liftAlgHom (φ : lpOneAlg M E →A[𝕜] B) :
    ∃ hb : ∀ m, ‖φ (single m 1)‖
      ≤ ‖φ.toContinuousLinearMap‖ * FiberTrivialization.weight (E := E) m,
      liftAlgHom (fun m => φ (single m 1)) ‖φ.toContinuousLinearMap‖ hb
        (continuousAlgHom_single_zero φ) (continuousAlgHom_single_add φ) = φ := by
  obtain ⟨hb, -⟩ := exists_eq_liftCLM φ.toContinuousLinearMap
  exact ⟨hb, eq_liftAlgHom_of_atoms φ hb⟩

end AlgHomOpNorm

/-! ### The reflection `x_k ↦ x_(−k)` -/

section Reflection

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddCommGroup M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [∀ m, CompleteSpace (E m)] [FiberTrivialization 𝕜 M E]
variable [DecidableEq M] [lpOneAlgConvCompat 𝕜 M E]
variable (hw : ∀ m,
  FiberTrivialization.weight (E := E) (-m) ≤ FiberTrivialization.weight (E := E) m)

/-- **The reflection** `(refl x)_k = x_(−k)`: the algebra lift of the monoid map `m ↦ e_(−m)`,
dominated at `C = 1` since the weight is symmetric (`hw : ∀ m, ω_(−m) ≤ ω_m`, equivalently
`ω_(−m) = ω_m`). -/
def refl : lpOneAlg M E →A[𝕜] lpOneAlg M E :=
  liftAlgHom (fun m => (single (-m) (1 : 𝕜) : lpOneAlg M E)) 1
    (fun m => by rw [norm_single, norm_one, one_mul, one_mul]; exact hw m)
    (by rw [neg_zero, ← one_eq_single_zero])
    (fun m n => by rw [single_mul_single, one_mul, neg_add])

/-- Atom face of the reflection: `refl e_m = e_(−m)`. -/
theorem refl_single (m : M) : refl hw (single m (1 : 𝕜) : lpOneAlg M E) = single (-m) 1 :=
  liftAlgHom_single _ _ _ _ _ m

/-- The reflection is a contraction. -/
theorem norm_refl_le (x : lpOneAlg M E) : ‖refl hw x‖ ≤ ‖x‖ :=
  (norm_liftAlgHom_apply_le _ _ _ _ _ x).trans_eq (one_mul _)

/-- The reflection is an involution. -/
theorem refl_refl (x : lpOneAlg M E) : refl hw (refl hw x) = x := by
  have h : (refl hw).comp (refl hw) = ContinuousAlgHom.id 𝕜 (lpOneAlg M E) :=
    continuousAlgHom_ext fun m => by
      rw [ContinuousAlgHom.comp_apply, refl_single, refl_single, neg_neg,
        ContinuousAlgHom.id_apply]
  exact DFunLike.congr_fun h x

/-- **Coefficient face of the reflection**: `(refl x)_k = x_(−k)`. -/
theorem toRealSeq_refl (x : lpOneAlg M E) (k : M) :
    toRealSeq (refl hw x) k = toRealSeq x (-k) := by
  let c : lpOneAlg M E →L[𝕜] 𝕜 :=
    ((FiberTrivialization.equivL (E := E) k).symm : E k →L[𝕜] 𝕜).comp (evalCLM k)
  have hc : ∀ y, c y = toRealSeq y k := fun _ => rfl
  have h := (hasSum_single_mapCLM (refl hw).toContinuousLinearMap x).mapL c
  rw [← hc]
  refine h.unique ?_
  convert hasSum_ite_eq (-k) (toRealSeq x (-k)) using 1
  funext m
  simp only [ContinuousAlgHom.coe_toContinuousLinearMap]
  rw [single_smul, map_smul, refl_single, map_smul, hc, toRealSeq_single, smul_eq_mul]
  by_cases hm : m = -k
  · rw [ite_eq_left (by rw [hm, neg_neg]), ite_eq_left hm, mul_one, hm]
  · rw [ite_eq_right (fun h => hm (by rw [h, neg_neg])), ite_eq_right hm, mul_zero]

end Reflection

/-! ### Index automorphisms -/

section IndexAut

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddCommMonoid M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [∀ m, CompleteSpace (E m)] [FiberTrivialization 𝕜 M E]
variable [DecidableEq M] [lpOneAlgConvCompat 𝕜 M E]

/-- **The index automorphism** of an additive automorphism `e : M ≃+ M` that does not increase
the weight (`he : ∀ m, ω_(e m) ≤ ω_m`): the algebra lift of `m ↦ e_(e m)` at constant `1`. On an
additive commutative index group with a symmetric weight, the reflection `refl` is the case
`e = AddEquiv.neg` (`autMap_neg_eq_refl`). -/
def autMap (e : M ≃+ M)
    (he : ∀ m, FiberTrivialization.weight (E := E) (e m) ≤ FiberTrivialization.weight (E := E) m) :
    lpOneAlg M E →A[𝕜] lpOneAlg M E :=
  liftAlgHom (fun m => (single (e m) (1 : 𝕜) : lpOneAlg M E)) 1
    (fun m => by rw [norm_single, norm_one, one_mul, one_mul]; exact he m)
    (by rw [map_zero, ← one_eq_single_zero])
    (fun m n => by rw [single_mul_single, one_mul, map_add])

/-- Atom computation of the index automorphism: `autMap e he e_m = e_(e m)`. -/
@[simp] theorem autMap_single (e : M ≃+ M)
    (he : ∀ m, FiberTrivialization.weight (E := E) (e m) ≤ FiberTrivialization.weight (E := E) m)
    (m : M) : autMap (𝕜 := 𝕜) e he (single m 1) = single (e m) 1 :=
  liftAlgHom_single _ _ _ _ _ m

end IndexAut

section IndexAutNeg

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} [AddCommGroup M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [∀ m, CompleteSpace (E m)] [FiberTrivialization 𝕜 M E]
variable [DecidableEq M] [lpOneAlgConvCompat 𝕜 M E]

/-- For a symmetric weight (`hw : ∀ m, ω_(−m) ≤ ω_m`), the index automorphism of the negation
`AddEquiv.neg M` is the reflection: `autMap (AddEquiv.neg M) _ = refl hw`. The hypothesis of
`autMap` is `hw` read through `AddEquiv.neg_apply`. -/
theorem autMap_neg_eq_refl
    (hw : ∀ m, FiberTrivialization.weight (E := E) (-m) ≤ FiberTrivialization.weight (E := E) m) :
    autMap (𝕜 := 𝕜) (AddEquiv.neg M) (fun m => by rw [AddEquiv.neg_apply]; exact hw m)
      = refl hw :=
  continuousAlgHom_ext fun m => by rw [autMap_single, refl_single, AddEquiv.neg_apply]

end IndexAutNeg

section ReflectionConj

open scoped ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜]
variable {M : Type*} [AddCommGroup M] {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [∀ m, CompleteSpace (E m)] [FiberTrivialization 𝕜 M E]
variable [DecidableEq M] [lpOneAlgConvCompat 𝕜 M E]
variable (hw : ∀ m,
  FiberTrivialization.weight (E := E) (-m) ≤ FiberTrivialization.weight (E := E) m)

/-- The coefficient conjugation commutes with the reflection: `κ ∘ refl = refl ∘ κ`. -/
theorem coeffConj_refl (x : lpOneAlg M E) : coeffConj (refl hw x) = refl hw (coeffConj x) :=
  ext_toRealSeq (funext fun k => by
    rw [toRealSeq_coeffConj, toRealSeq_refl, toRealSeq_refl, toRealSeq_coeffConj])

end ReflectionConj

end lpOneAlg

end RadiiPolynomial

end
