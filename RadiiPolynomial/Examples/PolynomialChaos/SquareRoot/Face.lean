import RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Certificate
import RadiiPolynomial.Core.Quadratic

/-!
# Square root of a polynomial chaos input: the unique coefficient root

One application of the radial ball theorem `exists_zero_of_radial_derivative` to the
preconditioned square-root map `x ↦ a (x x − input)` gives a Banach-algebra square root from
three bounds on the multiplier `a`. The Table 1 bounds `table1_solver_data` give the unique
square root in the closed ball of radius `0.074` about the center. The radial error estimate
bounds this same root's distance to the center by `325500 / 4403747` in the even Laurent norm.
-/

noncomputable section

open ContinuousLinearMap Metric
open RadiiPolynomial

namespace ChaosSquareRoot.Face

/-- A zero of the quadratic map `b + L x + B x x` from the radial ball theorem, with the radial
constant `K` bounding the symmetrized curvature of `A B` and an injective preconditioner `A`:
the zero lies in the open ball, satisfies the radial error bound, and is the only zero in the
closed ball. -/
private theorem quadratic_radial_closed
    {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {b : R} {L : X →L[ℝ] R} {B : X →L[ℝ] X →L[ℝ] R}
    {A : R →L[ℝ] X} {c : X} {r Y Z K : ℝ}
    (hr : 0 < r)
    (hY : ‖A (quadMap b L B c)‖ ≤ Y)
    (hZ : ‖ContinuousLinearMap.id ℝ X - A.comp (quadDeriv L B c)‖ ≤ Z)
    (hK : ‖quadComp A B + (quadComp A B).flip‖ ≤ K)
    (hinv : Y + Z * r + K * r ^ 2 / 2 < r) (hcon : Z + K * r < 1)
    (hA : Function.Injective A) :
    ∃ x ∈ ball c r, quadMap b L B x = 0 ∧
      ‖x - c‖ ≤ Y / (1 - Z - K * r / 2) ∧
      ∀ z ∈ closedBall c r, quadMap b L B z = 0 → z = x := by
  let G : X → X := fun x => A (quadMap b L B x)
  let DG : X → X →L[ℝ] X := fun x => A.comp (quadDeriv L B x)
  have hG (x : X) : HasFDerivAt G (DG x) x :=
    A.hasFDerivAt.comp x (hasFDerivAt_quadMap b L B x)
  have hvar (x : X) (_ : x ∈ ball c r) : ‖DG x - DG c‖ ≤ K * ‖x - c‖ := by
    change ‖A.comp (quadDeriv L B x) - A.comp (quadDeriv L B c)‖ ≤ _
    rw [← ContinuousLinearMap.comp_sub]
    exact (norm_comp_quadDeriv_sub_le A L B x c).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hDG (x : X) (_ : x ∈ ball c r) : HasFDerivWithinAt G (DG x) (ball c r) x :=
    (hG x).hasFDerivWithinAt
  obtain ⟨x, hx, hxG, _, hu⟩ :=
    exists_zero_of_radial_derivative hr hK₀ hDG hY hZ hvar hinv hcon
  have hden : Z + K * r / 2 < 1 := by
    linarith [mul_nonneg hK₀ hr.le]
  have herror := norm_zero_sub_center_le_of_radial_derivative hDG hY hZ hvar hx hxG hden
  refine ⟨x, hx, hA (hxG.trans A.map_zero.symm), herror,
    fun z hz hz0 => hu z hz (hG z).continuousAt.continuousWithinAt ?_⟩
  change A (quadMap b L B z) = 0
  rw [hz0, A.map_zero]

section SquareRoot

variable {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]

/-- A signed defect below one gives zero detection for the multiplier.
This is stronger than mere nonzeroness in a ring with zero divisors. -/
private theorem injective_mul_of_squareRoot_defect {a c : X} {Z : ℝ}
    (hZ : ‖1 - 2 * a * c‖ ≤ Z) (hz : Z < 1) :
    Function.Injective (ContinuousLinearMap.mul ℝ X a) := by
  intro x y hxy
  change a * x = a * y at hxy
  have hkernel : a * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
  have hfix : (1 - 2 * a * c) * (x - y) = x - y := by
    calc
      _ = (x - y) - 2 * c * (a * (x - y)) := by ring
      _ = _ := by rw [hkernel, mul_zero, sub_zero]
  have h := norm_mul_le (1 - 2 * a * c) (x - y)
  rw [hfix] at h
  have hb := h.trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg (x - y)))
  have hnorm : ‖x - y‖ = 0 := by
    by_contra! hn
    exact (not_le_of_gt
      (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) hz)) hb
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- A Banach-algebra square root from three bounds on the actual multiplier.
The half compensates for the two derivative contributions of the quadratic term. -/
private theorem squareRoot_radial_closed [CompleteSpace X] {a c input : X} {Y Z C r : ℝ}
    (hr : 0 < r)
    (hY : ‖a * (c * c - input)‖ ≤ Y)
    (hZ : ‖1 - 2 * a * c‖ ≤ Z)
    (hC : ‖a‖ ≤ C)
    (hrad : Y + Z * r + C * r ^ 2 < r) (hcon : Z + 2 * C * r < 1) :
    ∃ x ∈ closedBall c r, x * x = input ∧
      ‖x - c‖ ≤ Y / (1 - Z - 2 * C * r / 2) ∧
      ∀ z ∈ closedBall c r, z * z = input → z = x := by
  let B := ContinuousLinearMap.mul ℝ X
  let A := B a
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hDef : ‖ContinuousLinearMap.id ℝ X - A.comp (quadDeriv 0 B c)‖ ≤ Z := by
    have heq : ContinuousLinearMap.id ℝ X - A.comp (quadDeriv 0 B c) = B (1 - 2 * a * c) := by
      ext x
      simp only [A, B, sub_apply, id_apply, comp_apply, quadDeriv, add_apply, zero_apply,
        flip_apply, mul_apply']
      ring
    rw [heq]
    exact (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans hZ
  have hCurv : ‖quadComp A B + (quadComp A B).flip‖ ≤ 2 * C := by
    have hb : ‖quadComp A B‖ ≤ C := by
      refine opNorm_le_bound₂ _ hC0 fun x y => ?_
      change ‖a * (x * y)‖ ≤ C * ‖x‖ * ‖y‖
      calc
        _ ≤ ‖a‖ * ‖x * y‖ := norm_mul_le _ _
        _ ≤ C * (‖x‖ * ‖y‖) :=
          mul_le_mul hC (norm_mul_le _ _) (norm_nonneg _) hC0
        _ = _ := by ring
    exact (norm_quadComp_add_flip_le _ _).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hRes : ‖A (quadMap (-input) 0 B c)‖ ≤ Y := by
    change ‖a * (-input + 0 + c * c)‖ ≤ _
    simpa only [add_zero, add_comm, sub_eq_add_neg] using hY
  have h0 : Z < 1 := by nlinarith
  obtain ⟨x, hx, hFx, herror, hu⟩ := quadratic_radial_closed hr hRes hDef hCurv
    (by linarith) hcon (injective_mul_of_squareRoot_defect hZ h0)
  simp only [quadMap, zero_apply, add_zero, B, mul_apply', neg_add_eq_sub, sub_eq_zero] at hFx hu
  exact ⟨x, ball_subset_closedBall hx, hFx, herror, hu⟩

end SquareRoot

/-- The Table 1 square root in the closed ball of radius `0.074` satisfies the radial error
bound in the even Laurent norm. Uniqueness holds on the original ball. -/
theorem table1_positive_square_root_series_with_error :
    ∃ x ∈ closedBall center 0.074, x * x = input ∧
      ‖x - center‖ ≤ 325500 / 4403747 ∧
      ∀ z ∈ closedBall center 0.074, z * z = input → z = x := by
  obtain ⟨hY, hZ, hC⟩ := table1_solver_data
  obtain ⟨x, hx, hFx, herror, hu⟩ :=
    squareRoot_radial_closed (by norm_num : 0 < (0.074 : ℝ)) hY hZ hC
      (by norm_num) (by norm_num)
  exact ⟨x, hx, hFx, herror.trans (by norm_num), hu⟩

/-- The input of Table 1 has exactly one square root in the closed ball of radius `0.074` about
the center, in the norm of the even Laurent algebra. -/
theorem table1_positive_square_root_series :
    ∃! x ∈ closedBall center 0.074, x * x = input := by
  obtain ⟨x, hx, hFx, _, hu⟩ := table1_positive_square_root_series_with_error
  exact ⟨x, ⟨hx, hFx⟩, fun z ⟨hz, hz0⟩ => hu z hz hz0⟩

end ChaosSquareRoot.Face
