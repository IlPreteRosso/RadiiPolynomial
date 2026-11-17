import RadiiPolynomial.Core.Quadratic
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The normalized-flux residual of the BBM family

Data: a scalar field `𝕜`, a (non-unital, not necessarily commutative) normed ring `X` that is a
`𝕜`-normed space, a continuous `𝕜`-linear operator `K : X →L[𝕜] X` and a centre `b : X`. The
residual of the fixed-point form of the BBM equation with the normalized flux `a + a * a / 2` is

`residual K b a = a - b - K (a + (1/2) • (a * a))`.

The coefficient `1/2` fixes this flux; it is not a consequence of the abstract quadratic data.

Contents (namespace `RadiiPolynomial.BBM`):

* `residual K b a` and its bilinear part `residualBil K x y = -((1/2) • K (x * y))`
  (`residualBil_apply`), built from Mathlib's continuous multiplication
  `ContinuousLinearMap.mul 𝕜 X`.
* The identification with the quadratic map of `Core/Quadratic`:
  `residual_eq_quadMap` (`residual K b = quadMap (-b) (id - K) (residualBil K)`, pointwise) and
  `residual_eq_quadMap'`; the derivative `residualDeriv K a`
  (`h ↦ h - K (h + (1/2) • (a * h + h * a))`, `residualDeriv_apply`).
* The quadratic bound: `quadComp_residualBil_add_flip_apply`,
  `norm_quadComp_residualBil_add_flip_le_of_norm_half` (under `‖(1/2 : 𝕜)‖ ≤ 1/2`) and
  `norm_quadComp_residualBil_add_flip_le` (`≤ ‖A ∘ K‖`, for a real normed algebra `𝕜`).
* Existence and uniqueness of a zero in a closed ball, as corollaries of
  `quadratic_radii_theorem_local`: `existsUnique_zero_residual` (the four bounds of the radii
  theorem), `existsUnique_zero_residual_of_comp` (`Z₂` bounds `‖A ∘ K‖`), and with the identity as
  approximate inverse `norm_id_sub_residualDeriv_le`, `existsUnique_zero_residual_id`,
  `norm_residual_self_le` and `existsUnique_zero_residual_self` (centre `b`).
* Transport under a supplied map: for `Φ` preserving addition and multiplication (a
  `NonUnitalRingHomClass`; additivity gives `Φ ((1/2) • x) = (1/2) • Φ x`) and operators with
  `K' (Φ x) = Φ (K x)`, `residual_map` (`residual K' (Φ b) (Φ a) = Φ (residual K b a)`); if
  moreover `‖Φ x‖ ≤ ‖x‖`, `map_mem_closedBall_residual_eq_zero` sends a zero of `residual K b`
  in `closedBall b r` to a zero of `residual K' (Φ b)` in `closedBall (Φ b) r` (ball part through
  Mathlib's Lipschitz and closed-ball lemmas).

Consumed by `Examples/BBM/TaylorSource` (the source certificate) and `Examples/BBM/Dilation` (the transported zero).
-/

open Metric

noncomputable section

namespace RadiiPolynomial

namespace BBM

section Residual

variable {𝕜 X : Type*} [NormedField 𝕜] [NonUnitalSeminormedRing X] [NormedSpace 𝕜 X]

/-- The residual of the normalized flux: `residual K b a = a - b - K (a + (1/2) • (a * a))`. -/
def residual (K : X →L[𝕜] X) (b a : X) : X :=
  a - b - K (a + (1 / 2 : 𝕜) • (a * a))

end Residual

section Bilinear

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]

/-- The bilinear part `residualBil K x y = -((1/2) • K (x * y))`: the scalar `-(1/2)` times `K`
post-composed (`compL`) with Mathlib's continuous multiplication `ContinuousLinearMap.mul 𝕜 X`. -/
def residualBil (K : X →L[𝕜] X) : X →L[𝕜] X →L[𝕜] X :=
  (-(1 / 2 : 𝕜)) • (ContinuousLinearMap.compL 𝕜 X X X K).comp (ContinuousLinearMap.mul 𝕜 X)

@[simp] theorem residualBil_apply (K : X →L[𝕜] X) (x y : X) :
    residualBil K x y = -((1 / 2 : 𝕜) • K (x * y)) := by
  simp [residualBil, neg_smul]

end Bilinear

section Quadratic

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]

/-- `residual K b = quadMap (-b) (id - K) (residualBil K)`, pointwise. -/
theorem residual_eq_quadMap (K : X →L[𝕜] X) (b a : X) :
    residual K b a = quadMap (-b) (ContinuousLinearMap.id 𝕜 X - K) (residualBil K) a := by
  simp only [residual, quadMap, residualBil_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul]
  abel

/-- `residual K b = quadMap (-b) (id - K) (residualBil K)` as functions. -/
theorem residual_eq_quadMap' (K : X →L[𝕜] X) (b : X) :
    residual K b = quadMap (-b) (ContinuousLinearMap.id 𝕜 X - K) (residualBil K) :=
  funext (residual_eq_quadMap K b)

/-- The derivative of `residual K b` at `a` (it does not depend on `b`). -/
abbrev residualDeriv (K : X →L[𝕜] X) (a : X) : X →L[𝕜] X :=
  quadDeriv (ContinuousLinearMap.id 𝕜 X - K) (residualBil K) a

/-- `residualDeriv K a h = h - K (h + (1/2) • (a * h + h * a))`. -/
theorem residualDeriv_apply (K : X →L[𝕜] X) (a h : X) :
    residualDeriv K a h = h - K (h + (1 / 2 : 𝕜) • (a * h + h * a)) := by
  simp only [_root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, residualBil_apply, map_add,
    map_smul, smul_add]
  abel

/-- The symmetrized preconditioned bilinear part:
`(quadComp A B + flip) x y = -((1/2) • (A ∘ K) (x * y + y * x))` for `B = residualBil K`. -/
theorem quadComp_residualBil_add_flip_apply (A K : X →L[𝕜] X) (x y : X) :
    (quadComp A (residualBil K) + (quadComp A (residualBil K)).flip) x y =
      -((1 / 2 : 𝕜) • (A.comp K) (x * y + y * x)) := by
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply, quadComp_apply,
    residualBil_apply, map_neg, map_smul, ContinuousLinearMap.comp_apply, map_add, smul_add,
    neg_add]

/-- If `‖(1/2 : 𝕜)‖ ≤ 1/2`, submultiplicativity of `X` gives
`‖quadComp A B + flip‖ ≤ ‖A ∘ K‖` for `B = residualBil K`. -/
theorem norm_quadComp_residualBil_add_flip_le_of_norm_half (A K : X →L[𝕜] X)
    (hhalf : ‖(1 / 2 : 𝕜)‖ ≤ 1 / 2) :
    ‖quadComp A (residualBil K) + (quadComp A (residualBil K)).flip‖ ≤ ‖A.comp K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun x y => ?_
  rw [quadComp_residualBil_add_flip_apply, norm_neg, norm_smul]
  have h1 := (A.comp K).le_opNorm (x * y + y * x)
  have h2 : ‖x * y + y * x‖ ≤ 2 * (‖x‖ * ‖y‖) := by
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_mul_le x y, norm_mul_le y x]
  have hAK := norm_nonneg (A.comp K)
  have hxy := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have h3 : ‖(A.comp K) (x * y + y * x)‖ ≤ ‖A.comp K‖ * (2 * (‖x‖ * ‖y‖)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hAK)
  nlinarith [norm_nonneg (1 / 2 : 𝕜), norm_nonneg ((A.comp K) (x * y + y * x))]

end Quadratic

/-- `‖(1/2 : 𝕜)‖ = 1/2` in a normed division ring `𝕜` that is a real normed algebra. -/
private theorem norm_one_div_two {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜] :
    ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by
  rw [show (1 / 2 : 𝕜) = algebraMap ℝ 𝕜 (1 / 2) by rw [map_div₀, map_one, map_ofNat],
    norm_algebraMap', Real.norm_eq_abs, abs_of_pos (by norm_num)]

section QuadraticBound

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]

/-- The quadratic bound: `‖quadComp A B + flip‖ ≤ ‖A ∘ K‖` for `B = residualBil K`. -/
theorem norm_quadComp_residualBil_add_flip_le (A K : X →L[𝕜] X) :
    ‖quadComp A (residualBil K) + (quadComp A (residualBil K)).flip‖ ≤ ‖A.comp K‖ :=
  norm_quadComp_residualBil_add_flip_le_of_norm_half A K norm_one_div_two.le

/-- `Z₁` with `A = A† = id`: `‖id ∘ (id - D residual (ā))‖ ≤ κ (1 + ‖ā‖)` when `‖K‖ ≤ κ`. -/
theorem norm_id_sub_residualDeriv_le {K : X →L[𝕜] X} {κ : ℝ} (hK : ‖K‖ ≤ κ) (aBar : X) :
    ‖(ContinuousLinearMap.id 𝕜 X).comp (ContinuousLinearMap.id 𝕜 X - residualDeriv K aBar)‖ ≤
      κ * (1 + ‖aBar‖) := by
  have hκ : 0 ≤ κ := (norm_nonneg K).trans hK
  rw [ContinuousLinearMap.id_comp]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [_root_.sub_apply, ContinuousLinearMap.id_apply, residualDeriv_apply,
    sub_sub_cancel]
  refine (K.le_opNorm _).trans ?_
  have hs : ‖h + (1 / 2 : 𝕜) • (aBar * h + h * aBar)‖ ≤ (1 + ‖aBar‖) * ‖h‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_one_div_two]
    have := (norm_add_le (aBar * h) (h * aBar)).trans
      (add_le_add (norm_mul_le aBar h) (norm_mul_le h aBar))
    nlinarith [norm_nonneg h, norm_nonneg aBar]
  rw [mul_assoc]
  exact mul_le_mul hK hs (norm_nonneg _) hκ

end QuadraticBound

section Centre

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NonUnitalSeminormedRing X] [NormedSpace 𝕜 X]

/-- `Y₀` at the centre `b`: `‖residual K b b‖ ≤ κ (‖b‖ + ‖b‖²/2)` when `‖K‖ ≤ κ`. -/
theorem norm_residual_self_le {K : X →L[𝕜] X} {κ : ℝ} (hK : ‖K‖ ≤ κ) (b : X) :
    ‖residual K b b‖ ≤ κ * (‖b‖ + ‖b‖ ^ 2 / 2) := by
  have hκ : 0 ≤ κ := (norm_nonneg K).trans hK
  rw [residual, sub_self, zero_sub, norm_neg]
  refine (K.le_opNorm _).trans (mul_le_mul hK ?_ (norm_nonneg _) hκ)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_one_div_two]
  nlinarith [norm_mul_le b b]

end Centre

section Radii

/-! The compatibility `IsScalarTower ℝ 𝕜 X` that `quadratic_radii_theorem_local` takes is supplied
by Mathlib's `Real.isScalarTower` (a Hausdorff topological group carries at most one topological
`ℝ`-module structure), so it is not a hypothesis here. -/

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NonUnitalNormedRing X] [NormedSpace 𝕜 X] [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]
  [NormedSpace ℝ X] [CompleteSpace X]

/-- The radii-polynomial certificate for `residual K b`: under the four bounds of
`quadratic_radii_theorem_local` (with `B = residualBil K`), `residual K b` has exactly one zero in
`closedBall xBar r₀`. -/
theorem existsUnique_zero_residual {K : X →L[𝕜] X} {b xBar : X} {A A_dagger : X →L[𝕜] X}
    {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ} (hr₀ : 0 < r₀)
    (hY₀ : ‖A (residual K b xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 X - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - residualDeriv K xBar)‖ ≤ Z₁)
    (hZ₂ : ‖quadComp A (residualBil K) + (quadComp A (residualBil K)).flip‖ ≤ Z₂)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0)
    (hA : Function.Injective A) :
    ∃! xTilde ∈ closedBall xBar r₀, residual K b xTilde = 0 := by
  rw [residual_eq_quadMap'] at hY₀ ⊢
  exact quadratic_radii_theorem_local hr₀ hY₀ hZ₀ hZ₁ hZ₂ hrad hA

/-- The certificate with the quadratic bound supplied by the algebra: `Z₂` bounds `‖A ∘ K‖`. -/
theorem existsUnique_zero_residual_of_comp {K : X →L[𝕜] X} {b xBar : X}
    {A A_dagger : X →L[𝕜] X} {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ} (hr₀ : 0 < r₀)
    (hY₀ : ‖A (residual K b xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 X - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - residualDeriv K xBar)‖ ≤ Z₁)
    (hZ₂ : ‖A.comp K‖ ≤ Z₂)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0)
    (hA : Function.Injective A) :
    ∃! xTilde ∈ closedBall xBar r₀, residual K b xTilde = 0 :=
  existsUnique_zero_residual hr₀ hY₀ hZ₀ hZ₁
    ((norm_quadComp_residualBil_add_flip_le A K).trans hZ₂) hrad hA

/-- With the identity as approximate inverse: if `‖K‖ ≤ κ`, `0 < r`, `‖residual K b ā‖ ≤ Y₀`
and `Y₀ + (κ (1 + ‖ā‖) - 1) r + κ r² < 0`, then `residual K b` has exactly one zero in
`closedBall ā r`. -/
theorem existsUnique_zero_residual_id {K : X →L[𝕜] X} {b aBar : X} {κ Y₀ r : ℝ}
    (hK : ‖K‖ ≤ κ) (hr : 0 < r) (hY : ‖residual K b aBar‖ ≤ Y₀)
    (hrad : Y₀ + (κ * (1 + ‖aBar‖) - 1) * r + κ * r ^ 2 < 0) :
    ∃! a ∈ closedBall aBar r, residual K b a = 0 := by
  refine existsUnique_zero_residual_of_comp (A := ContinuousLinearMap.id 𝕜 X)
    (A_dagger := ContinuousLinearMap.id 𝕜 X) (Z₀ := 0) (Z₁ := κ * (1 + ‖aBar‖)) (Z₂ := κ) hr
    (by simpa using hY) (by simp) (norm_id_sub_residualDeriv_le hK aBar)
    (by rw [ContinuousLinearMap.id_comp]; exact hK) ?_ fun _ _ h => h
  unfold generalRadiiPolynomial
  linarith

/-- At the centre `b`: if `‖K‖ ≤ κ`, `0 < r` and
`κ (‖b‖ + ‖b‖²/2) + (κ (1 + ‖b‖) - 1) r + κ r² < 0`, then `residual K b` has exactly one zero in
`closedBall b r`. -/
theorem existsUnique_zero_residual_self {K : X →L[𝕜] X} {b : X} {κ r : ℝ} (hK : ‖K‖ ≤ κ)
    (hr : 0 < r) (hrad : κ * (‖b‖ + ‖b‖ ^ 2 / 2) + (κ * (1 + ‖b‖) - 1) * r + κ * r ^ 2 < 0) :
    ∃! a ∈ closedBall b r, residual K b a = 0 :=
  existsUnique_zero_residual_id hK hr (norm_residual_self_le hK b) hrad

end Radii

section Transport

variable {𝕜 X Y F : Type*} [NormedField 𝕜]
  [NonUnitalSeminormedRing X] [NormedSpace 𝕜 X] [NonUnitalSeminormedRing Y] [NormedSpace 𝕜 Y]
  [FunLike F X Y] [NonUnitalRingHomClass F X Y]

/-- **Naturality**: if `Φ` preserves addition and multiplication and `K' (Φ x) = Φ (K x)` for
every `x`, then `residual K' (Φ b) (Φ a) = Φ (residual K b a)`. No `𝕜`-linearity of `Φ` is
assumed: additivity gives `Φ ((1/2) • x) = (1/2) • Φ x` (if `2 = 0` in `𝕜`, then `1/2 = 0`). -/
theorem residual_map {K : X →L[𝕜] X} {K' : Y →L[𝕜] Y} (Φ : F)
    (hK : ∀ x, K' (Φ x) = Φ (K x)) (b a : X) :
    residual K' (Φ b) (Φ a) = Φ (residual K b a) := by
  have hhalf : ∀ x : X, Φ ((1 / 2 : 𝕜) • x) = (1 / 2 : 𝕜) • Φ x := by
    intro x
    by_cases h2 : (2 : 𝕜) = 0
    · rw [one_div, h2, inv_zero, zero_smul, zero_smul, map_zero]
    · have hx : x = (1 / 2 : 𝕜) • x + (1 / 2 : 𝕜) • x := by
        rw [← add_smul, ← two_mul, mul_one_div_cancel h2, one_smul]
      rw [show Φ ((1 / 2 : 𝕜) • x) = (1 / 2 : 𝕜) • ((2 : 𝕜) • Φ ((1 / 2 : 𝕜) • x)) by
          rw [smul_smul, one_div_mul_cancel h2, one_smul],
        two_smul, ← map_add, ← hx]
  rw [residual, residual, map_sub, map_sub, ← hK, map_add Φ, hhalf, map_mul Φ]

/-- **Zero transport**: under the hypotheses of `residual_map` and the contraction bound
`‖Φ x‖ ≤ ‖x‖`, a zero `a ∈ closedBall b r` of `residual K b` goes to a zero
`Φ a ∈ closedBall (Φ b) r` of `residual K' (Φ b)`. -/
theorem map_mem_closedBall_residual_eq_zero {K : X →L[𝕜] X} {K' : Y →L[𝕜] Y} (Φ : F)
    (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖) (hK : ∀ x, K' (Φ x) = Φ (K x)) {b a : X} {r : ℝ}
    (ha : a ∈ closedBall b r) (hza : residual K b a = 0) :
    Φ a ∈ closedBall (Φ b) r ∧ residual K' (Φ b) (Φ a) = 0 :=
  ⟨by simpa only [Real.toNNReal_one, NNReal.coe_one, one_mul] using
      (AddMonoidHomClass.lipschitz_of_bound Φ 1 fun x =>
        (hΦ x).trans_eq (one_mul _).symm).mapsTo_closedBall b r ha,
    by rw [residual_map Φ hK, hza, map_zero]⟩

end Transport

end BBM

end RadiiPolynomial

end
