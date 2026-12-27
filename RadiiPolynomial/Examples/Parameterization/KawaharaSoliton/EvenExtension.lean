import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Numbers

/-!
# An even solitary wave of the Kawahara equation: the even extension and the kernel

From the half line to the line. `evenExt` extends a chain of derivatives with vanishing odd orders
at 0 to an even function of class `C^4`, and `evenExt_iter` identifies its iterated derivatives. For
the equation `f - l1 f'' + l2 f'''' + 15 u f = 0`, the concomitant of two solutions that decay with
their derivatives through order 3 vanishes at 0 (`concomitant`); from this every solution on the
line with this decay is a real multiple of the derivative of the wave (`kernel`).
-/

open Filter Topology Set ComplexConjugate

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

/-- A sequence of successive derivatives on `(-1, ∞)`. -/
def DerivChain (f : ℕ → ℝ → ℝ) : Prop := ∀ k x, -1 < x → HasDerivAt (f k) (f (k + 1) x) x

/-! ### Even extension of a function on the half line -/

/-- The function `f k` on `[0, ∞)`, extended to the line with the parity of `k`. For a chain of
derivatives with `f 1 0 = f 3 0 = 0` it is the `k`-th derivative of the even extension of `f 0`, for
`k ≤ 4` (`evenExt_iter`). -/
noncomputable def evenExt (f : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then f k x else (-1) ^ k * f k (-x)

variable {f : ℕ → ℝ → ℝ}

theorem evenExt_of_nonneg (k : ℕ) {x : ℝ} (h : 0 ≤ x) : evenExt f k x = f k x := ite_eq_left h

theorem evenExt_of_neg (k : ℕ) {x : ℝ} (h : x < 0) : evenExt f k x = (-1) ^ k * f k (-x) :=
  ite_eq_right (not_le.2 h)

theorem evenExt_abs {k : ℕ} (hk : Even k) (x : ℝ) : evenExt f k x = f k |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [evenExt_of_nonneg _ h, abs_of_nonneg h]
  · rw [evenExt_of_neg _ h, abs_of_neg h, hk.neg_one_pow, one_mul]

private theorem refl_deriv {g : ℝ → ℝ} {g' x : ℝ} (k : ℕ) (h : HasDerivAt g g' (-x)) :
    HasDerivAt (fun y => (-1) ^ k * g (-y)) ((-1) ^ (k + 1) * g') x := by
  have h1 := (h.comp x (hasDerivAt_neg x)).const_mul ((-1 : ℝ) ^ k)
  refine h1.congr_deriv ?_
  rw [pow_succ]; ring

/-- If the first and the third function of the chain vanish at 0, the even and odd extensions form a
chain of derivatives on the line, through order 4. -/
theorem evenExt_deriv (hf : DerivChain f) (h1 : f 1 0 = 0) (h3 : f 3 0 = 0) {k : ℕ} (hk : k ≤ 3)
    (x : ℝ) :
    HasDerivAt (evenExt f k) (evenExt f (k + 1) x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [evenExt_of_neg _ h]
    refine (refl_deriv k (hf k (-x) (by linarith))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy using evenExt_of_neg k hy
  · have r : HasDerivWithinAt (evenExt f k) (evenExt f (k + 1) 0) (Ici 0) 0 := by
      rw [evenExt_of_nonneg _ le_rfl]
      exact (hf k 0 (by norm_num)).hasDerivWithinAt.congr (fun y hy => evenExt_of_nonneg k hy)
        (evenExt_of_nonneg k le_rfl)
    have l : HasDerivWithinAt (evenExt f k) (evenExt f (k + 1) 0) (Iic 0) 0 := by
      have h0 : f k 0 = (-1) ^ k * f k (-0) := by
        rw [neg_zero]; interval_cases k <;> simp [h1, h3]
      have h0' : f (k + 1) 0 = (-1) ^ (k + 1) * f (k + 1) 0 := by
        interval_cases k <;> norm_num [h1, h3]
      rw [evenExt_of_nonneg _ le_rfl, h0']
      have h2 := refl_deriv (x := 0) k (by rw [neg_zero]; exact hf k 0 (by norm_num))
      refine h2.hasDerivWithinAt.congr (fun y hy => ?_) ((evenExt_of_nonneg k le_rfl).trans h0)
      rcases (show y ≤ 0 from hy).lt_or_eq with hy | rfl
      · exact evenExt_of_neg k hy
      · exact (evenExt_of_nonneg k le_rfl).trans h0
    have := l.union r
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [evenExt_of_nonneg _ h.le]
    refine (hf k x (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using evenExt_of_nonneg k (le_of_lt hy)

/-- The iterated derivatives of the even extension, through order 4, if the first and the third
function of the chain vanish at 0. -/
theorem evenExt_iter (hf : DerivChain f) (h1 : f 1 0 = 0) (h3 : f 3 0 = 0) :
    ∀ k ≤ 4, iteratedDeriv k (evenExt f 0) = evenExt f k := by
  intro k
  induction k with
  | zero => intro _; exact iteratedDeriv_zero
  | succ k ih =>
    intro hk
    rw [iteratedDeriv_succ, ih (by omega)]
    exact funext fun x => (evenExt_deriv hf h1 h3 (by omega) x).deriv

/-- If the first and the third function of the chain vanish at 0, the even extension is of class
`C^4`. -/
theorem evenExt_contDiff (hf : DerivChain f) (h1 : f 1 0 = 0) (h3 : f 3 0 = 0) :
    ContDiff ℝ 4 (evenExt f 0) := by
  have hd : ∀ m ≤ 3, Differentiable ℝ (evenExt f m) := fun m hm x =>
    (evenExt_deriv hf h1 h3 hm x).differentiableAt
  have h4 : Continuous (evenExt f 4) := by
    have e : evenExt f 4 = fun x => f 4 |x| := funext (evenExt_abs (by decide))
    rw [e]
    have hc : ContinuousOn (f 4) (Ioi (-1)) := fun x hx =>
      (hf 4 x hx).continuousAt.continuousWithinAt
    exact hc.comp_continuous continuous_abs fun x =>
      show (-1 : ℝ) < |x| by linarith [abs_nonneg x]
  have h : ContDiff ℝ (4 : ℕ) (evenExt f 0) := by
    refine contDiff_nat_iff_iteratedDeriv.2 ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [evenExt_iter hf h1 h3 m hm]
      rcases hm.lt_or_eq with h | rfl
      · exact (hd m (by omega)).continuous
      · exact h4
    · rw [evenExt_iter hf h1 h3 m hm.le]
      exact hd m (by omega)
  exact_mod_cast h

theorem evenExt_even : Function.Even (evenExt f 0) := fun x => by
  rw [evenExt_abs (by decide), evenExt_abs (by decide), abs_neg]

theorem evenExt_lim {k : ℕ} (h : Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (evenExt f k) atTop (𝓝 0) ∧ Tendsto (evenExt f k) atBot (𝓝 0) := by
  constructor
  · refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx using (evenExt_of_nonneg k hx).symm
  · have h2 := (h.comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ k)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx using (evenExt_of_neg k hx).symm

/-! ### The concomitant -/

/-- Two solutions of the same self-adjoint equation that tend to 0 at `+∞` with their derivatives up
to order 3 have concomitant 0 at `x = 0`. -/
theorem concomitant {U : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {P : ℕ → ℝ → ℂ}
    (hW : ∀ k ≤ 3, ∀ x, 0 ≤ x → HasDerivAt (W k) (W (k + 1) x) x)
    (hP : ∀ k ≤ 3, ∀ x, 0 ≤ x → HasDerivAt (P k) (P (k + 1) x) x)
    (oW : ∀ x, 0 ≤ x → W 0 x - l1 * W 2 x + l2 * W 4 x + 15 * (U x * W 0 x) = 0)
    (oP : ∀ x, 0 ≤ x → P 0 x - l1 * P 2 x + l2 * P 4 x + 15 * (U x * P 0 x) = 0)
    (lW : ∀ k ≤ 3, Tendsto (W k) atTop (𝓝 0)) (lP : ∀ k ≤ 3, Tendsto (P k) atTop (𝓝 0)) :
    (l2 : ℂ) * (W 3 0 * P 0 0 - W 2 0 * P 1 0 + W 1 0 * P 2 0 - W 0 0 * P 3 0)
      - l1 * (W 1 0 * P 0 0 - W 0 0 * P 1 0) = 0 := by
  set J : ℝ → ℂ := fun x =>
    (l2 : ℂ) * (W 3 x * P 0 x - W 2 x * P 1 x + W 1 x * P 2 x - W 0 x * P 3 x)
      - l1 * (W 1 x * P 0 x - W 0 x * P 1 x) with hJ
  have w : ∀ k ≤ 3, ∀ x, 0 ≤ x → HasDerivAt (fun y => (W k y : ℂ)) (W (k + 1) x : ℂ) x :=
    fun k hk x hx => (hW k hk x hx).ofReal_comp
  have d : ∀ x, 0 ≤ x → HasDerivAt J 0 x := by
    intro x hx
    have h1 := ((((w 3 le_rfl x hx).mul (hP 0 (by omega) x hx)).sub
      ((w 2 (by omega) x hx).mul (hP 1 (by omega) x hx))).add
      ((w 1 (by omega) x hx).mul (hP 2 (by omega) x hx))).sub
      ((w 0 (by omega) x hx).mul (hP 3 le_rfl x hx))
    have h2 := ((w 1 (by omega) x hx).mul (hP 0 (by omega) x hx)).sub
      ((w 0 (by omega) x hx).mul (hP 1 (by omega) x hx))
    refine ((h1.const_mul (l2 : ℂ)).sub (h2.const_mul (l1 : ℂ))).congr_deriv ?_
    have a : (W 0 x : ℂ) - l1 * W 2 x + l2 * W 4 x + 15 * (U x * W 0 x) = 0 := by
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (oW x hx)
    linear_combination P 0 x * a - W 0 x * oP x hx
  have c : ∀ x, 0 ≤ x → J x = J 0 := fun x hx =>
    constant_of_has_deriv_right_zero (fun y hy => (d y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (d y hy.1).hasDerivWithinAt) x ⟨hx, le_rfl⟩
  have t : ∀ k ≤ 3, Tendsto (fun x => (W k x : ℂ)) atTop (𝓝 0) := fun k hk => by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (lW k hk)
    rw [Complex.ofReal_zero] at h
    exact h
  have lJ : Tendsto J atTop (𝓝 0) := by
    have h1 := (((((t 3 le_rfl).mul (lP 0 (by omega))).sub
      ((t 2 (by omega)).mul (lP 1 (by omega)))).add
      ((t 1 (by omega)).mul (lP 2 (by omega)))).sub
        ((t 0 (by omega)).mul (lP 3 le_rfl))).const_mul (l2 : ℂ)
    have h2 := (((t 1 (by omega)).mul (lP 0 (by omega))).sub
      ((t 0 (by omega)).mul (lP 1 (by omega)))).const_mul (l1 : ℂ)
    simpa using h1.sub h2
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 0] with x hx using (c x hx).symm)) lJ

/-! ### Uniqueness for the linear equation -/

/-- For `U` continuous on `[0, ∞)`, a solution of the linear equation there with zero data of orders
0 to 3 at 0 is zero. -/
theorem linear_unique {U : ℝ → ℝ} (hU : ContinuousOn U (Ici 0)) {Z : ℕ → ℝ → ℝ}
    (hZ : ∀ k ≤ 3, ∀ x, 0 ≤ x → HasDerivAt (Z k) (Z (k + 1) x) x)
    (oZ : ∀ x, 0 ≤ x → Z 0 x - l1 * Z 2 x + l2 * Z 4 x + 15 * (U x * Z 0 x) = 0)
    (z : ∀ k ≤ 3, Z k 0 = 0) {x : ℝ} (hx : 0 ≤ x) : Z 0 x = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hU.mono (fun y (hy : y ∈ Icc 0 x) => hy.1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hx⟩)
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun y => (Z 0 y, Z 1 y, Z 2 y, Z 3 y)) (f' := fun y => (Z 1 y, Z 2 y, Z 3 y, Z 4 y))
    (K := 14 * (2 + 15 * C)) (a := 0) (b := x) ?_ ?_ ?_ ?_ x ⟨hx, le_rfl⟩
  · exact congrArg Prod.fst h
  · intro y hy
    exact ((hZ 0 (by omega) y hy.1).prodMk ((hZ 1 (by omega) y hy.1).prodMk
      ((hZ 2 (by omega) y hy.1).prodMk (hZ 3 le_rfl y hy.1)))).continuousAt.continuousWithinAt
  · intro y hy
    exact ((hZ 0 (by omega) y hy.1).prodMk ((hZ 1 (by omega) y hy.1).prodMk
      ((hZ 2 (by omega) y hy.1).prodMk (hZ 3 le_rfl y hy.1)))).hasDerivWithinAt
  · simp only [z 0 (by omega), z 1 (by omega), z 2 (by omega), z 3 le_rfl]; rfl
  · intro y hy
    set N := ‖(Z 0 y, Z 1 y, Z 2 y, Z 3 y)‖ with hN
    have b : |Z 0 y| ≤ N ∧ |Z 1 y| ≤ N ∧ |Z 2 y| ≤ N ∧ |Z 3 y| ≤ N := by
      have := le_refl N
      rwa [hN, norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff] at this
    obtain ⟨b0, b1, b2, b3⟩ := b
    have hN0 : 0 ≤ N := norm_nonneg _
    have hu : |U y| ≤ C := hC y ⟨hy.1, hy.2.le⟩
    have b4 : |Z 4 y| ≤ 14 * (2 + 15 * C) * N := by
      have o := oZ y hy.1
      have e : Z 4 y = 2880 / 239 * (1 / 12 * Z 2 y - Z 0 y - 15 * (U y * Z 0 y)) := by
        norm_num [l1, l2] at o; linarith
      have p : |U y * Z 0 y| ≤ C * N := by rw [abs_mul]; gcongr
      have hCN : 0 ≤ C * N := by positivity
      rw [e, abs_le]
      obtain ⟨p1, p2⟩ := abs_le.1 p
      obtain ⟨q1, q2⟩ := abs_le.1 b0
      obtain ⟨r1, r2⟩ := abs_le.1 b2
      constructor <;> nlinarith
    have hK : N ≤ 14 * (2 + 15 * C) * N := by nlinarith [mul_nonneg hC0 hN0]
    rw [norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff]
    exact ⟨b1.trans hK, b2.trans hK, b3.trans hK, b4⟩

/-! ### The kernel -/

/-- The equation of the derivative of the wave. -/
private theorem deriv_ode {U : ℕ → ℝ → ℝ} (hU : DerivChain U)
    (oU : ∀ x, -1 < x → U 0 x - l1 * U 2 x + l2 * U 4 x + 15 / 2 * (U 0 x * U 0 x) = 0)
    {x : ℝ} (hx : -1 < x) :
    U 1 x - l1 * U 3 x + l2 * U 5 x + 15 * (U 0 x * U 1 x) = 0 := by
  have h1 := (((hU 0 x hx).sub ((hU 2 x hx).const_mul (l1 : ℝ))).add
    ((hU 4 x hx).const_mul (l2 : ℝ))).add (((hU 0 x hx).mul (hU 0 x hx)).const_mul (15 / 2 : ℝ))
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) _ x := h1.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (oU y hy).symm)
  have h3 := h2.unique (hasDerivAt_const x (0 : ℝ))
  linear_combination h3

/-- **The decaying kernel of the linearization at the even wave.** Let `U 0` solve the equation of
the wave on `(-1, ∞)` and tend to 0 at `+∞` with all its derivatives, with `U'(0) = U'''(0) = 0` and
`U''(0) ≠ 0`, and let `u` be its even extension. Let `P` be one complex solution
of the linearized equation on `[0, ∞)` that tends to 0 at `+∞` with its derivatives through order 3,
with `Im (P'(0) conj P'''(0)) ≠ 0` and `P(0) ≠ 0`. Then every solution `W 0` on the line that tends
to 0 at both ends with its derivatives through order 3 is a real multiple of the derivative of the
wave. The conclusion is written on the two half lines, with the derivative `U 1` on `[0, ∞)`. -/
theorem kernel {U : ℕ → ℝ → ℝ} (hU : DerivChain U)
    (oU : ∀ x, -1 < x → U 0 x - l1 * U 2 x + l2 * U 4 x + 15 / 2 * (U 0 x * U 0 x) = 0)
    (lU : ∀ k, Tendsto (U k) atTop (𝓝 0)) (u1 : U 1 0 = 0) (u3 : U 3 0 = 0) (u2 : U 2 0 ≠ 0)
    {P : ℕ → ℝ → ℂ} (hP : ∀ k ≤ 3, ∀ x, 0 ≤ x → HasDerivAt (P k) (P (k + 1) x) x)
    (oP : ∀ x, 0 ≤ x → P 0 x - l1 * P 2 x + l2 * P 4 x + 15 * (U 0 x * P 0 x) = 0)
    (lP : ∀ k ≤ 3, Tendsto (P k) atTop (𝓝 0)) (p0 : P 0 0 ≠ 0) (p13 : (P 1 0 * conj (P 3 0)).im ≠ 0)
    {u : ℝ → ℝ} (hu : ∀ x, 0 ≤ x → u x = U 0 x) (hev : Function.Even u) {W : ℕ → ℝ → ℝ}
    (hW : ∀ k ≤ 3, ∀ x, HasDerivAt (W k) (W (k + 1) x) x)
    (oW : ∀ x, W 0 x - l1 * W 2 x + l2 * W 4 x + 15 * (u x * W 0 x) = 0)
    (lW : ∀ k ≤ 3, Tendsto (W k) atTop (𝓝 0)) (lW' : ∀ k ≤ 3, Tendsto (W k) atBot (𝓝 0)) :
    ∃ a : ℝ, ∀ x, 0 ≤ x → W 0 x = a * U 1 x ∧ W 0 (-x) = -(a * U 1 x) := by
  set R : ℕ → ℝ → ℝ := fun k x => (-1) ^ k * W k (-x) with hR
  have hR' : ∀ k ≤ 3, ∀ x, HasDerivAt (R k) (R (k + 1) x) x := fun k hk x =>
    refl_deriv k (hW k hk (-x))
  have oW1 : ∀ x, 0 ≤ x → W 0 x - l1 * W 2 x + l2 * W 4 x + 15 * (U 0 x * W 0 x) = 0 :=
    fun x hx => by rw [← hu x hx]; exact oW x
  have oR : ∀ x, 0 ≤ x → R 0 x - l1 * R 2 x + l2 * R 4 x + 15 * (U 0 x * R 0 x) = 0 := by
    intro x hx
    have := oW (-x)
    rw [hev x, hu x hx] at this
    simp only [hR]
    linear_combination this
  have lR : ∀ k ≤ 3, Tendsto (R k) atTop (𝓝 0) := fun k hk => by
    simpa using ((lW' k hk).comp tendsto_neg_atTop_atBot).const_mul ((-1 : ℝ) ^ k)
  have hU' : ∀ k ≤ 3, ∀ x, 0 ≤ x → HasDerivAt (U (k + 1)) (U (k + 1 + 1) x) x :=
    fun k _ x hx => hU (k + 1) x (by linarith)
  have oU' : ∀ x, 0 ≤ x → U 1 x - l1 * U 3 x + l2 * U 5 x + 15 * (U 0 x * U 1 x) = 0 :=
    fun x hx => deriv_ode hU oU (by linarith)
  have c1 := concomitant (fun k hk x _ => hW k hk x) hP oW1 oP lW lP
  have c2 := concomitant (fun k hk x _ => hR' k hk x) hP oR oP lR lP
  have c3 := concomitant (W := fun k => U (k + 1)) hU' hP oU' oP (fun k _ => lU (k + 1)) lP
  have L2 : (l2 : ℂ) ≠ 0 := by norm_num [l2]
  simp only [hR, neg_zero, u1, u3] at c2 c3
  push_cast at c2 c3
  have even1 : ((l1 * W 0 0 - l2 * W 2 0 : ℝ) : ℂ) * P 1 0 = ((l2 * W 0 0 : ℝ) : ℂ) * P 3 0 := by
    push_cast
    linear_combination (1 / 2 : ℂ) * c1 + (1 / 2 : ℂ) * c2
  have odd1 : (l2 : ℂ) * (W 3 0 * P 0 0 + W 1 0 * P 2 0) - l1 * (W 1 0 * P 0 0) = 0 := by
    linear_combination (1 / 2 : ℂ) * c1 - (1 / 2 : ℂ) * c2
  have p3 : P 3 0 ≠ 0 := by rintro h; simp [h] at p13
  have w02 : l1 * W 0 0 - l2 * W 2 0 = 0 := by
    have h1 : ((l1 * W 0 0 - l2 * W 2 0 : ℝ) : ℂ) * (P 1 0 * conj (P 3 0))
        = ((l2 * W 0 0 * Complex.normSq (P 3 0) : ℝ) : ℂ) := by
      rw [← mul_assoc, even1, mul_assoc, Complex.mul_conj]; push_cast; ring
    have h2 := congrArg Complex.im h1
    rw [Complex.im_ofReal_mul, Complex.ofReal_im] at h2
    exact (mul_eq_zero.1 h2).resolve_right p13
  have w0 : W 0 0 = 0 := by
    rw [w02, Complex.ofReal_zero, zero_mul] at even1
    have h1 := (mul_eq_zero.1 even1.symm).resolve_right p3
    have h2 : (l2 : ℝ) * W 0 0 = 0 := by exact_mod_cast h1
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num [l2])
  have w2 : W 2 0 = 0 := by
    rw [w0, mul_zero, zero_sub, neg_eq_zero] at w02
    exact (mul_eq_zero.1 w02).resolve_left (by norm_num [l2])
  have w13 : W 3 0 * U 2 0 = U 4 0 * W 1 0 := by
    have h1 : ((l2 : ℂ) * P 0 0) * ((W 3 0 * U 2 0 - U 4 0 * W 1 0 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination (U 2 0 : ℂ) * odd1 - (W 1 0 : ℂ) * c3
    have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero L2 p0)
    exact sub_eq_zero.1 (by exact_mod_cast h2)
  have cU : ContinuousOn (U 0) (Ici 0) := fun x hx =>
    (hU 0 x (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt
  have main : ∀ (Y : ℕ → ℝ → ℝ) (b : ℝ), (∀ k ≤ 3, ∀ x, HasDerivAt (Y k) (Y (k + 1) x) x) →
      (∀ x, 0 ≤ x → Y 0 x - l1 * Y 2 x + l2 * Y 4 x + 15 * (U 0 x * Y 0 x) = 0) →
      Y 0 0 = 0 → Y 2 0 = 0 → Y 1 0 = b * U 2 0 → Y 3 0 = b * U 4 0 →
      ∀ x, 0 ≤ x → Y 0 x = b * U 1 x := by
    intro Y b hY oY y0 y2 y1 y3 x hx
    refine sub_eq_zero.1 (linear_unique (Z := fun k x => Y k x - b * U (k + 1) x) cU
      (fun k hk x hx => (hY k hk x).sub ((hU' k hk x hx).const_mul b))
      (fun x hx => by linear_combination oY x hx - b * oU' x hx) (fun k hk => ?_) hx)
    interval_cases k
    · simp [y0, u1]
    · simp [y1]
    · simp [y2, u3]
    · simp [y3]
  refine ⟨W 1 0 / U 2 0, fun x hx => ⟨?_, ?_⟩⟩
  · exact main W _ hW oW1 w0 w2 (by field_simp) (by field_simp; linear_combination w13) x hx
  · have := main R (-(W 1 0 / U 2 0)) hR' oR (by simp [hR, w0]) (by simp [hR, w2])
      (by simp only [hR, neg_zero]; field_simp)
      (by simp only [hR, neg_zero]; field_simp; linear_combination -w13) x hx
    simpa [hR] using this

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
