import Mathlib.Analysis.Normed.Operator.Mul
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Aeval

/-!
# The change of a power series under substitution

Let `f` have coefficients in `l1Weighted ν` and let `x`, `y` be elements of a complete normed
algebra `B`, not necessarily commutative, with `‖x‖ ≤ ν` and `‖y‖ < ν`. Write `E_x f` for the value
`l1Weighted.aeval_of_norm_le ν x hx f`; its definition asks for `‖1‖ = 1`. The two laws below that
contain `E_x f` are stated with this evaluator and inherit its class `NormOneClass`; the underlying
equalities do not need it. This file gives one bounded linear map
`l1Weighted.secant` from coefficients to bounded operators on `B`. On the atom of degree `n` it is
`powSecant x y n`, the map `h ↦ ∑ xⁱ h yʲ` over `i + j + 1 = n`, defined by the recursion
`P₀ = 0`, `Pₙ₊₁ h = xⁿ h + Pₙ h y`. No division by `x - y` occurs.

* `l1Weighted.aeval_sub_eq_secant`: `E_x f - E_y f = secant f (x - y)`.
* `l1Weighted.norm_secant_le`: `‖secant f‖ ≤ ‖f‖ / (ν - S)` for `‖y‖ ≤ S < ν`. Only `y` needs the
  gap; `x` may have norm `ν`.
* `l1Weighted.secant_gen_mul`: `secant (e₁ f) h = E_x f h + secant f h y`, the step of a Horner
  recursion.
* `l1Weighted.secant_apply_eq_mul`: `secant f h = secant f 1 * h` if `h` commutes with `y`.

See also `powDivDiff` in `Core/Monomial.lean`: for commuting `x`, `y` the value at one,
`powSecant x y n 1`, equals the divided difference `powDivDiff x y n`; this file does not import it.
-/

noncomputable section

namespace RadiiPolynomial

/-! ### The ordered secant of a power -/

section PowSecant

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The ordered secant of `z ↦ zⁿ` at `x` and `y`: the operator `h ↦ ∑ xⁱ h yʲ` over
`i + j + 1 = n`, by the recursion `Pₙ₊₁ h = xⁿ h + Pₙ h y`. -/
def powSecant (x y : B) : ℕ → B →L[ℝ] B
  | 0 => 0
  | n + 1 => ContinuousLinearMap.mul ℝ B (x ^ n) +
      ((ContinuousLinearMap.mul ℝ B).flip y).comp (powSecant x y n)

@[simp] theorem powSecant_zero (x y : B) : powSecant x y 0 = 0 := rfl

theorem powSecant_succ_apply (x y : B) (n : ℕ) (h : B) :
    powSecant x y (n + 1) h = x ^ n * h + powSecant x y n h * y := rfl

/-- The ordered secant at the direction `x - y` is the difference of the powers. -/
theorem powSecant_apply_sub (x y : B) (n : ℕ) : powSecant x y n (x - y) = x ^ n - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powSecant_succ_apply, ih, mul_sub, sub_mul, pow_succ, pow_succ]
    abel

/-- On a direction that commutes with `y` the ordered secant is the multiplication by its value at
one. Nothing is asked of `x`. -/
theorem powSecant_apply_eq_mul (x : B) {y h : B} (hy : Commute h y) (n : ℕ) :
    powSecant x y n h = powSecant x y n 1 * h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powSecant_succ_apply, powSecant_succ_apply, ih, mul_one, add_mul, mul_assoc, mul_assoc,
      hy.eq]

/-- The weight bound of the ordered secants. Only `y` is strictly inside the radius `R`. -/
theorem norm_powSecant_le {x y : B} {R S : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ S)
    (hS : S < R) (n : ℕ) : ‖powSecant x y n‖ ≤ 1 / (R - S) * R ^ n := by
  have hR : 0 < R - S := sub_pos.2 hS
  have hS₀ : 0 ≤ S := (norm_nonneg y).trans hy
  induction n with
  | zero => rw [powSecant_zero, norm_zero]; positivity
  | succ n ih =>
    have h₁ : ‖ContinuousLinearMap.mul ℝ B (x ^ n)‖ ≤ R ^ n := by
      cases n with
      | zero => exact ContinuousLinearMap.opNorm_le_bound _ (by simp) fun h => by simp
      | succ n =>
        exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ B _).trans
          ((norm_pow_le' x n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg x) hx _))
    have h₂ : ‖((ContinuousLinearMap.mul ℝ B).flip y).comp (powSecant x y n)‖ ≤
        ‖powSecant x y n‖ * S :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
        refine (norm_mul_le (powSecant x y n h) y).trans ?_
        rw [mul_right_comm]
        exact mul_le_mul ((powSecant x y n).le_opNorm h) hy (norm_nonneg y) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add h₁ (h₂.trans
      (mul_le_mul_of_nonneg_right ih hS₀))).trans_eq ?_)
    rw [pow_succ]
    field_simp
    ring

end PowSecant

/-! ### The ordered secant of a power series -/

namespace l1Weighted

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
variable {ν : PosReal} {x y : B}

/-- **The ordered secant of a power series**: the bounded linear map from coefficients to operators
on `B` whose value on the atom of degree `n` is `powSecant x y n`. -/
def secant (hx : ‖x‖ ≤ (ν : ℝ)) (hy : ‖y‖ < (ν : ℝ)) : l1Weighted ν →L[ℝ] B →L[ℝ] B :=
  lpOneAlg.liftCLM (powSecant x y) (1 / ((ν : ℝ) - ‖y‖)) fun n => by
    rw [WeightedScalar.fiberTrivialization_weight]
    exact norm_powSecant_le hx le_rfl hy n

@[simp] theorem secant_single (hx : ‖x‖ ≤ (ν : ℝ)) (hy : ‖y‖ < (ν : ℝ)) (n : ℕ) :
    secant hx hy (lpOneAlg.single n 1) = powSecant x y n := by
  rw [secant, lpOneAlg.liftCLM_single, one_smul]

/-- The norm bound with the gap `ν - S`, for any bound `S < ν` of `‖y‖`. -/
theorem norm_secant_le {S : ℝ} (hx : ‖x‖ ≤ (ν : ℝ)) (hy : ‖y‖ ≤ S) (hS : S < (ν : ℝ))
    (f : l1Weighted ν) : ‖secant hx (hy.trans_lt hS) f‖ ≤ ‖f‖ / ((ν : ℝ) - S) := by
  rw [div_eq_mul_one_div, mul_comm]
  refine lpOneAlg.norm_le_of_cols _ (fun n => ?_) f
  rw [secant_single, WeightedScalar.fiberTrivialization_weight]
  exact norm_powSecant_le hx hy hS n

private theorem aeval_of_norm_le_single [NormOneClass B] (hx : ‖x‖ ≤ (ν : ℝ)) (n : ℕ) :
    aeval_of_norm_le ν x hx (lpOneAlg.single n 1) = x ^ n :=
  lpOneAlg.geomAeval_single ℝ ν x 1 (lpOneAlg.pow_le_of_norm_le ν hx) n

/-- **The change of the value**: `E_x f - E_y f = secant f (x - y)`. -/
theorem aeval_sub_eq_secant [NormOneClass B] (hx : ‖x‖ ≤ (ν : ℝ)) (hy : ‖y‖ < (ν : ℝ))
    (f : l1Weighted ν) :
    aeval_of_norm_le ν x hx f - aeval_of_norm_le ν y hy.le f = secant hx hy f (x - y) := by
  have h : (aeval_of_norm_le ν x hx).toContinuousLinearMap -
      (aeval_of_norm_le ν y hy.le).toContinuousLinearMap = (secant hx hy).flip (x - y) :=
    lpOneAlg.continuousLinearMap_ext fun n => by
      change aeval_of_norm_le ν x hx (lpOneAlg.single n 1) -
        aeval_of_norm_le ν y hy.le (lpOneAlg.single n 1) =
          secant hx hy (lpOneAlg.single n 1) (x - y)
      rw [aeval_of_norm_le_single, aeval_of_norm_le_single, secant_single, powSecant_apply_sub]
  exact congr($h f)

/-- **The product with the generator**: the step of a Horner recursion, with `y` on the right. -/
theorem secant_gen_mul [NormOneClass B] (hx : ‖x‖ ≤ (ν : ℝ)) (hy : ‖y‖ < (ν : ℝ))
    (f : l1Weighted ν) (h : B) :
    secant hx hy (lpOneAlg.single 1 1 * f) h =
      aeval_of_norm_le ν x hx f * h + secant hx hy f h * y := by
  have e : ((secant hx hy).flip h).comp (lpOneAlg.mulLeftCLM (lpOneAlg.single 1 1)) =
      ((ContinuousLinearMap.mul ℝ B).flip h).comp (aeval_of_norm_le ν x hx).toContinuousLinearMap +
        ((ContinuousLinearMap.mul ℝ B).flip y).comp ((secant hx hy).flip h) :=
    lpOneAlg.continuousLinearMap_ext fun n => by
      have h₁ : (lpOneAlg.single 1 1 * lpOneAlg.single n 1 : l1Weighted ν) =
          lpOneAlg.single (n + 1) 1 := by
        rw [lpOneAlg.single_mul_single, one_mul, add_comm]
      rw [ContinuousLinearMap.comp_apply, lpOneAlg.mulLeftCLM_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply]
      refine (congr(secant hx hy $h₁ h)).trans ?_
      rw [secant_single]
      exact congr($(aeval_of_norm_le_single hx n) * h + $(secant_single hx hy n) h * y).symm
  exact congr($e f)

/-- **The scalar form**: on a direction that commutes with `y` the secant is the multiplication by
its value at one. -/
theorem secant_apply_eq_mul (hx : ‖x‖ ≤ (ν : ℝ)) (hy : ‖y‖ < (ν : ℝ)) {h : B} (hh : Commute h y)
    (f : l1Weighted ν) : secant hx hy f h = secant hx hy f 1 * h := by
  have e : (secant hx hy).flip h =
      ((ContinuousLinearMap.mul ℝ B).flip h).comp ((secant hx hy).flip 1) :=
    lpOneAlg.continuousLinearMap_ext fun n => by
      change secant hx hy (lpOneAlg.single n 1) h = secant hx hy (lpOneAlg.single n 1) 1 * h
      rw [secant_single, powSecant_apply_eq_mul x hh]
  exact congr($e f)

end l1Weighted

end RadiiPolynomial

end
