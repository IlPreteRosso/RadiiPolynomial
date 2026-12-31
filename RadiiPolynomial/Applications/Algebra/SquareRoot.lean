import Mathlib.Analysis.Normed.Module.HahnBanach
import RadiiPolynomial.Core.Theorem
import RadiiPolynomial.Core.Quadratic

/-!
# Square roots in real normed algebras

Squaring is injective on the closed ball of radius `t ≥ 0` about `t • 1`.
The Hahn–Banach import supplies the real norming functional for the boundary
argument. The radial existence and error estimates below use a commutative algebra.
-/

noncomputable section
open ContinuousLinearMap Metric
open RadiiPolynomial
namespace RadiiPolynomial.SquareRoot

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
    (hinv : Y + Z * r + K * r ^ 2 / 2 < r)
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
  have hDG (x : X) (_ : x ∈ ball c r) : HasFDerivWithinAt G (DG x) (ball c r) x :=
    (hG x).hasFDerivWithinAt
  obtain ⟨x, hx, hxG, _, hu⟩ :=
    exists_zero_of_radial_derivative hr hDG hY hZ hvar hinv
  have hden : Z + K * r / 2 < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hr.le, (norm_nonneg _).trans hY]
  have herror := norm_zero_sub_center_le_of_radial_derivative hDG hY hZ hvar hx hxG hden
  refine ⟨x, hx, hA (hxG.trans A.map_zero.symm), herror,
    fun z hz hz0 => hu z hz (hG z).continuousAt.continuousWithinAt ?_⟩
  change A (quadMap b L B z) = 0
  rw [hz0, A.map_zero]

section Injectivity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A norming functional for a fixed point of the average of left and right
multiplication still attains the same value after either operation. -/
private theorem norming_step {p q w : A} {D : ℝ} (f : A →L[ℝ] ℝ)
    (hf : ‖f‖ = 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hw : ‖w‖ ≤ D ∧ f w = D ∧ p * w + w * q = w + w) :
    (‖p * w‖ ≤ D ∧ f (p * w) = D ∧ p * (p * w) + p * w * q = p * w + p * w) ∧
    (‖w * q‖ ≤ D ∧ f (w * q) = D ∧ p * (w * q) + w * q * q = w * q + w * q) := by
  obtain ⟨hw, he, ha⟩ := hw
  have hl : ‖p * w‖ ≤ D := (norm_mul_le p w).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hw)
  have hr : ‖w * q‖ ≤ D := (norm_mul_le w q).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hq).trans hw)
  have bound (v : A) (hv : ‖v‖ ≤ D) : f v ≤ D :=
    (le_abs_self _).trans ((f.le_opNorm v).trans (by rwa [hf, one_mul]))
  have hs := congrArg f ha
  rw [map_add, map_add, he] at hs
  refine ⟨⟨hl, by linarith [bound _ hl, bound _ hr], ?_⟩, ⟨hr, by linarith [bound _ hl, bound _ hr], ?_⟩⟩
  · rw [mul_assoc p w q, ← mul_add, ha, mul_add]
  · rw [← mul_assoc p w q, ← add_mul, ha, add_mul]

private theorem eq_of_power_balance {p q : A} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (ha : p * (p - q) + (p - q) * q = (p - q) + (p - q)) : p = q := by
  by_contra hne
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨f, hf, he⟩ := exists_dual_vector ℝ (p - q) hd.ne'
  let good (w : A) := ‖w‖ ≤ ‖p - q‖ ∧ f w = ‖p - q‖ ∧ p * w + w * q = w + w
  have right (j : ℕ) : good ((p - q) * q ^ j) := by
    induction j with
    | zero => rw [pow_zero, mul_one]; exact ⟨le_rfl, he, ha⟩
    | succ j ih => rw [pow_succ, ← mul_assoc]; exact (norming_step f hf hp hq ih).2
  have both (i j : ℕ) : good (p ^ i * ((p - q) * q ^ j)) := by
    induction i with
    | zero => rw [pow_zero, one_mul]; exact right j
    | succ i ih => rw [pow_succ', mul_assoc]; exact (norming_step f hf hp hq ih).1
  have tel (n j : ℕ) : f ((p ^ n - q ^ n) * q ^ j) = n * ‖p - q‖ := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      have step : (p ^ (n+1) - q ^ (n+1)) * q ^ j =
          p ^ n * ((p - q) * q ^ j) + (p ^ n - q ^ n) * q ^ (j+1) := by
        rw [pow_succ p, pow_succ q, pow_succ' q j, ← mul_assoc (p ^ n - q ^ n),
          ← mul_assoc, ← add_mul, mul_sub, sub_mul (p ^ n) (q ^ n) q, sub_add_sub_cancel]
      rw [step, map_add, (both n j).2.1, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ‖p - q‖)
  have hn' : 0 < n := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ‖p - q‖) hn
  have h := (le_abs_self _).trans (f.le_opNorm (p ^ n - q ^ n))
  rw [hf, one_mul] at h
  have ht := tel n 0
  rw [pow_zero, mul_one] at ht
  rw [ht] at h
  have hb := add_le_add ((norm_pow_le' p hn').trans (pow_le_one₀ (norm_nonneg _) hp))
    ((norm_pow_le' q hn').trans (pow_le_one₀ (norm_nonneg _) hq))
  rw [one_add_one_eq_two] at hb
  exact ((div_lt_iff₀ hd).mp hn).not_ge (h.trans ((norm_sub_le _ _).trans hb))

/-- Squaring is injective on any ball contained by the displayed bound in the
closed ball about `t • 1` of radius `t`. This includes the boundary. We need no
commutativity, completeness or normalization of the unit. For commuting roots
the strict inequality gives a short proof by factoring the difference of
squares and using the norm bound. At equality this argument loses strictness.

For contractions `p` and `q` with equal squares of `1 - p` and `1 - q`, the
difference `d = p - q` satisfies `p * d + d * q = d + d`. A norming functional
for `d` takes its maximum on the whole orbit `p^i * d * q^j`. Telescoping
forces `d = 0`. -/
theorem eq_of_center_gap (c y z : A) (r t : ℝ)
    (gap : r + ‖c - t • (1 : A)‖ ≤ t)
    (hy : y ∈ Metric.closedBall c r) (hz : z ∈ Metric.closedBall c r)
    (he : y * y = z * z) : y = z := by
  have near (x : A) (hx : x ∈ Metric.closedBall c r) : ‖t • (1 : A) - x‖ ≤ t := by
    rw [norm_sub_rev]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact (norm_sub_le_norm_sub_add_norm_sub x c _).trans ((add_le_add_left hx _).trans gap)
  rcases ((norm_nonneg _).trans (near y hy)).eq_or_lt with ht | ht
  · subst t
    simp at near
    exact (near y hy).trans (near z hz).symm
  let u (x : A) := t⁻¹ • (t • (1 : A) - x)
  have bound (x : A) (hx : x ∈ Metric.closedBall c r) : ‖u x‖ ≤ 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
    exact (inv_mul_le_iff₀ ht).mpr (by rw [mul_one]; exact near x hx)
  have form (x : A) : t • (1 - u x) = x := by
    simp only [u, smul_sub, smul_inv_smul₀ ht.ne', sub_sub_cancel]
  have hh : (1 - u y) * (1 - u y) = (1 - u z) * (1 - u z) := by
    apply (smul_right_injective A ht.ne')
    apply (smul_right_injective A ht.ne')
    dsimp only
    rw [← smul_mul_assoc, ← smul_mul_assoc t (1 - u z), ← mul_smul_comm,
      ← mul_smul_comm t (t • (1 - u z)), form, form, he]
  have hu : u y = u z := by
    apply eq_of_power_balance (bound y hy) (bound z hz)
    simp only [sub_mul, mul_sub, one_mul, mul_one] at hh ⊢
    linear_combination (norm := abel) hh
  rw [← form y, hu, form]

end Injectivity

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
  by_contra hne
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact hz.not_ge ((mul_le_mul_iff_left₀ hp).mp (by simpa only [one_mul] using hb))

/-- A Banach-algebra square root from three bounds on the actual multiplier.
The quadratic term has radial constant `2 * C`; its half gives the `C * r ^ 2` of the test
and the `C * r` of the bound. -/
theorem exists_radial_closed [CompleteSpace X] {a c input : X} {Y Z C r : ℝ}
    (hr : 0 < r)
    (hY : ‖a * (c * c - input)‖ ≤ Y)
    (hZ : ‖1 - 2 * a * c‖ ≤ Z)
    (hC : ‖a‖ ≤ C)
    (hrad : Y + Z * r + C * r ^ 2 < r) :
    ∃ x ∈ closedBall c r, x * x = input ∧
      ‖x - c‖ ≤ Y / (1 - Z - C * r) ∧
      ∀ z ∈ closedBall c r, z * z = input → z = x := by
  let B := ContinuousLinearMap.mul ℝ X
  let A := B a
  have hDef : ‖ContinuousLinearMap.id ℝ X - A.comp (quadDeriv 0 B c)‖ ≤ Z := by
    have heq : ContinuousLinearMap.id ℝ X - A.comp (quadDeriv 0 B c) = B (1 - 2 * a * c) := by
      ext x
      simp only [A, B, sub_apply, id_apply, comp_apply, quadDeriv, add_apply, zero_apply,
        flip_apply, mul_apply']
      ring
    rw [heq]
    exact (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans hZ
  have hCurv : ‖quadComp A B + (quadComp A B).flip‖ ≤ 2 * C := by
    have hb : quadComp A B = mulLeftRight ℝ X a := by
      ext x y
      simp [A, B, mul_assoc, mul_comm x y]
    refine (norm_quadComp_add_flip_le A B).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [hb]
    exact (opNorm_mulLeftRight_apply_le ℝ X a).trans hC
  have hRes : ‖A (quadMap (-input) 0 B c)‖ ≤ Y := by
    change ‖a * (-input + 0 + c * c)‖ ≤ _
    simpa only [add_zero, add_comm, sub_eq_add_neg] using hY
  have h0 : Z < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hr.le, (norm_nonneg _).trans hY,
      mul_nonneg ((norm_nonneg _).trans hC) (sq_nonneg r)]
  obtain ⟨x, hx, hFx, herror, hu⟩ := quadratic_radial_closed hr hRes hDef hCurv
    (by linarith) (injective_mul_of_squareRoot_defect hZ h0)
  rw [show 2 * C * r / 2 = C * r by ring] at herror
  simp only [quadMap, zero_apply, add_zero, B, mul_apply', neg_add_eq_sub, sub_eq_zero] at hFx hu
  exact ⟨x, ball_subset_closedBall hx, hFx, herror, hu⟩

end SquareRoot

end RadiiPolynomial.SquareRoot
