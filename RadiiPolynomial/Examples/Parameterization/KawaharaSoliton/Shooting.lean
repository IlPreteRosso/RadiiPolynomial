import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import RadiiPolynomial.Core.FixedPoint
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Series

/-!
# An even solitary wave of the Kawahara equation: the manifold parameter and the eigenparameter

`family wt g s` has the coefficients `(m or 1) g m n s^m conj(s)^n`, with one complex parameter `s`
on the stable manifold of 0. `exists_manifoldParameter` finds the parameter of an even wave as the
fixed point of a preconditioned shooting map on a ball of radius `10^-6`
(`RadiiPolynomial.exists_solution_of_ball_contraction`). `exists_eigenparameter` finds `nu` as a
zero of a continuous real function with opposite signs at the ends of the interval.
-/

open Finset ComplexConjugate Filter Topology

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

open ComplexBall

/-- The scaled family `(m or 1) g_(m,n) s^m conj(s)^n`. -/
noncomputable def family (wt : Bool) (g : ℕ → ℕ → ℂ) (s : ℂ) (p : ℕ × ℕ) : ℂ :=
  (if wt then (p.1 : ℂ) else 1) * g p.1 p.2 * (s ^ p.1 * conj s ^ p.2)

/-- The exponents as a function of the pair `p = (m, n)`. -/
noncomputable def exponents (mu : ℂ) (p : ℕ × ℕ) : ℂ := exponent mu p.1 p.2

/-- The sum `∑ family_p z_p^k`, the value at `x = 0` of the `k`-th derivative up to sign. -/
noncomputable def valueAtZero (wt : Bool) (g : ℕ → ℕ → ℂ) (mu : ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑' p, family wt g s p * exponents mu p ^ k

/-- The coefficient bound `20 * 0.46 ^ (m + n)` in every degree. -/
def Majorized (g : ℕ → ℕ → ℂ) : Prop := ∀ m n, ‖g m n‖ ≤ 20 * (46 / 100) ^ (m + n)

/-- The bound for the modulus of the manifold parameter. -/
noncomputable abbrev ρ : ℝ := 2245 / 10000

private theorem core_bd {g : ℕ → ℕ → ℂ} (hg : Majorized g) (m n : ℕ) :
    ‖g m n‖ * (ρ ^ m * ρ ^ n) ≤ 20 * (104 / 1000) ^ (m + n) := by
  refine (mul_le_mul_of_nonneg_right (hg m n) (by positivity)).trans ?_
  rw [← pow_add, mul_assoc, ← mul_pow]
  gcongr
  norm_num

private theorem wt_bd (wt : Bool) (p : ℕ × ℕ) :
    ‖(if wt then (p.1 : ℂ) else 1)‖ ≤ (p.1 : ℝ) + p.2 + 1 := by
  have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  cases wt <;> simp <;> linarith

private theorem family_bd (wt : Bool) {g : ℕ → ℕ → ℂ} (hg : Majorized g) {s : ℂ} (hs : ‖s‖ ≤ ρ)
    (p : ℕ × ℕ) :
    ‖family wt g s p‖ ≤ ((p.1 : ℝ) + p.2 + 1) * (20 * (104 / 1000) ^ (p.1 + p.2)) := by
  rw [family, mul_assoc, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj]
  refine mul_le_mul (wt_bd wt p) ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
    (core_bd hg p.1 p.2)) (by positivity) (by positivity)
  gcongr

private theorem zpow_bd {mu : ℂ} (hmu : ‖mu‖ ≤ 23 / 10) {k : ℕ} (hk : k ≤ 3) (p : ℕ × ℕ) :
    ‖exponents mu p ^ k‖ ≤ 1217 / 100 * ((p.1 : ℝ) + p.2 + 1) ^ 3 := by
  have h1 : (1 : ℝ) ≤ 23 / 10 * ((p.1 : ℝ) + p.2 + 1) := by
    have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
    linarith
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (exponent_norm hmu p.1 p.2) k).trans
    ((pow_le_pow_right₀ h1 hk).trans ?_)
  rw [mul_pow]
  gcongr
  norm_num

private theorem obs_small (wt : Bool) {g : ℕ → ℕ → ℂ} (hg : Majorized g) {s : ℂ} (hs : ‖s‖ ≤ ρ)
    {mu : ℂ} (hmu : ‖mu‖ ≤ 23 / 10) {k : ℕ} (hk : k ≤ 3) :
    Small fun p => family wt g s p * exponents mu p ^ k := by
  intro p
  rw [norm_mul]
  refine (mul_le_mul (family_bd wt hg hs p) (zpow_bd hmu hk p) (norm_nonneg _)
    (by positivity)).trans ?_
  have : (0 : ℝ) < ((p.1 : ℝ) + p.2 + 1) ^ 4 * (104 / 1000) ^ (p.1 + p.2) := by positivity
  nlinarith

/-- The value at `x = 0` of a derivative of a family lies in the ball computed from the tables. -/
private theorem obs_mem (wt : Bool) {g : ℕ → ℕ → ℂ} {G : ℕ → ℕ → ComplexBall} (hg : Majorized g)
    (hG : ∀ m n, m + n ≤ truncationDegree → Mem (g m n) (G m n)) {s : ℂ} (hs : ‖s‖ ≤ ρ)
    {S : ComplexBall} (hS : Mem s S)
    {mu : ℂ} (hmu : ‖mu‖ ≤ 23 / 10) {M : ComplexBall} (hM : Mem mu M) {k : ℕ} (hk : k ≤ 3) :
    Mem (valueAtZero wt g mu k s) (obsB wt G M k S) := by
  refine headB_mem (obs_small wt hg hs hmu hk) fun m n hmn => ?_
  have h1 := (((hG m n hmn).mul ((exponent_mem hM m n).pow k)).mul
    ((hS.pow m).mul (hS.conj.pow n))).smul
    (if wt then (m : ℚ) else 1)
  convert h1 using 1
  cases wt <;> simp [family, exponents] <;> ring

/-- A majorized family with `|s| ≤ ρ`, `|mu| ≤ 2.3` and `Re mu ≥ 0` satisfies the premises of the
double series. -/
theorem admissible_family (wt : Bool) {g : ℕ → ℕ → ℂ} (hg : Majorized g) {s : ℂ} (hs : ‖s‖ ≤ ρ)
    {mu : ℂ}
    (hmu : ‖mu‖ ≤ 23 / 10) (hre : 0 ≤ mu.re) : Admissible (family wt g s) (exponents mu) where
  re p := by
    rw [exponents, exponent_re]
    have := lam_re_ge
    positivity
  sum k := by
    refine ((summable_poly_geom (k + 1) (r := 104 / 1000 * (37 / 5)) (by norm_num)
      (by norm_num)).mul_left
      (20 * (23 / 10) ^ k * Real.exp 3)).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    have h1 := family_bd wt hg hs p
    have h2 : ‖exponents mu p‖ ^ k ≤ (23 / 10 * ((p.1 : ℝ) + p.2 + 1)) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) (exponent_norm hmu p.1 p.2) k
    have h3 : Real.exp (exponents mu p).re ≤ Real.exp 3 * (37 / 5) ^ (p.1 + p.2) := by
      have h4 : (exponents mu p).re ≤ 3 + ((p.1 + p.2 : ℕ) : ℝ) * 2 := by
        refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
          ((exponent_norm' hmu p.1 p.2).trans ?_)
        push_cast
        have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        linarith
      have h5 : Real.exp 2 ≤ 37 / 5 := by
        have h6 := Real.exp_one_lt_d9
        have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h7]
        nlinarith [Real.exp_pos 1]
      refine (Real.exp_le_exp.2 h4).trans ?_
      rw [Real.exp_add, Real.exp_natCast_mul]
      gcongr
    refine (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]
    ring

theorem maj_a : Majorized waveCoeff := waveCoeff_maj

theorem norm_zero_le : ‖(0 : ℂ)‖ ≤ 23 / 10 := by norm_num

/-! ### Secants -/

/-- `∑_(j < m) s^j t^(m-1-j)`. -/
private noncomputable def gs (s t : ℂ) (m : ℕ) : ℂ := ∑ j ∈ range m, s ^ j * t ^ (m - 1 - j)

private theorem gs_mul (s t : ℂ) (m : ℕ) : gs s t m * (s - t) = s ^ m - t ^ m :=
  (Commute.all s t).geom_sum₂_mul m

private theorem gs_norm {s t : ℂ} (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) (m : ℕ) :
    ‖gs s t m‖ ≤ 5 * m * ρ ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gs]
  · have h1 : ‖gs s t m‖ ≤ ∑ _j ∈ range m, ρ ^ (m - 1) := norm_sum_le_of_le _ fun j hj => by
      rw [mem_range] at hj
      rw [norm_mul, norm_pow, norm_pow, show m - 1 = j + (m - 1 - j) by omega, pow_add,
        show j + (m - 1 - j) - j = m - 1 - j by omega]
      gcongr
    refine h1.trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h2 : (0 : ℝ) < ρ ^ q := by positivity
    have h3 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have e : 5 * ((q + 1 : ℕ) : ℝ) * (ρ ^ q * ρ) = 11225 / 10000 * (((q + 1 : ℕ) : ℝ) * ρ ^ q) := by
      ring
    rw [Nat.add_sub_cancel, pow_succ, e]
    exact le_mul_of_one_le_left (mul_pos h3 h2).le (by norm_num)

private theorem gs_mem {s t : ℂ} {S : ComplexBall} (hs : Mem s S) (ht : Mem t S) (m : ℕ) :
    Mem (gs s t m) (gsB S S m) := mem_sum fun j _ => (hs.pow j).mul (ht.pow _)

/-- The terms of the secant coefficient in `s - t` of the `k`-th sum. -/
private noncomputable def sec1 (k : ℕ) (s t : ℂ) (p : ℕ × ℕ) : ℂ :=
  waveCoeff p.1 p.2 * exponents 0 p ^ k * (gs s t p.1 * conj s ^ p.2)

/-- The terms of the secant coefficient in `conj (s - t)` of the `k`-th sum. -/
private noncomputable def sec2 (k : ℕ) (s t : ℂ) (p : ℕ × ℕ) : ℂ :=
  waveCoeff p.1 p.2 * exponents 0 p ^ k * (t ^ p.1 * gs (conj s) (conj t) p.2)

private theorem sec_aux {k : ℕ} (hk : k ≤ 3) (p : ℕ × ℕ) {b : ℂ}
    (hb : ‖b‖ ≤ 5 * ((p.1 : ℝ) + p.2 + 1) * (ρ ^ p.1 * ρ ^ p.2)) :
    ‖waveCoeff p.1 p.2 * exponents 0 p ^ k * b‖
      ≤ 1500 * (((p.1 : ℝ) + p.2 + 1) ^ 4 * (104 / 1000) ^ (p.1 + p.2)) := by
  rw [norm_mul, norm_mul]
  have h1 := core_bd maj_a p.1 p.2
  have h2 := zpow_bd norm_zero_le hk p
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hb (norm_nonneg _)
    (by positivity)).trans ?_
  have h3 : (0 : ℝ) < ((p.1 : ℝ) + p.2 + 1) ^ 4 := by positivity
  have h4 : (0 : ℝ) < (104 / 1000) ^ (p.1 + p.2) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 h3.le
  nlinarith [mul_pos h3 h4]

private theorem sec1_small {k : ℕ} (hk : k ≤ 3) {s t : ℂ} (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) :
    Small (sec1 k s t) := by
  intro p
  refine sec_aux hk p ?_
  rw [norm_mul, norm_pow, RCLike.norm_conj]
  refine (mul_le_mul (gs_norm hs ht p.1) (pow_le_pow_left₀ (norm_nonneg _) hs p.2) (by positivity)
    (by positivity)).trans ?_
  rw [mul_assoc _ (ρ ^ p.1)]
  gcongr
  have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  linarith

private theorem sec2_small {k : ℕ} (hk : k ≤ 3) {s t : ℂ} (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) :
    Small (sec2 k s t) := by
  intro p
  refine sec_aux hk p ?_
  rw [norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht p.1)
    (gs_norm (by rwa [RCLike.norm_conj]) (by rwa [RCLike.norm_conj]) p.2) (by positivity)
    (by positivity)).trans ?_
  rw [show ρ ^ p.1 * (5 * p.2 * ρ ^ p.2) = 5 * p.2 * (ρ ^ p.1 * ρ ^ p.2) by ring]
  gcongr
  have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  linarith

private theorem ta_mem (m n : ℕ) (h : m + n ≤ truncationDegree) : Mem (waveCoeff m n) (TA m n) :=
  waveCoeff_mem _ m n rfl h

private theorem sec1_mem {k : ℕ} (hk : k ≤ 3) {s t : ℂ} (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ)
    {S : ComplexBall} (hS : Mem s S) (hT : Mem t S) : Mem (∑' p, sec1 k s t p) (sec1B TA k S) :=
  headB_mem (sec1_small hk hs ht) fun m n h =>
    ((ta_mem m n h).mul ((exponent_mem mem_zero m n).pow k)).mul
      ((gs_mem hS hT m).mul (hS.conj.pow n))

private theorem sec2_mem {k : ℕ} (hk : k ≤ 3) {s t : ℂ} (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ)
    {S : ComplexBall} (hS : Mem s S) (hT : Mem t S) : Mem (∑' p, sec2 k s t p) (sec2B TA k S) :=
  headB_mem (sec2_small hk hs ht) fun m n h =>
    ((ta_mem m n h).mul ((exponent_mem mem_zero m n).pow k)).mul
      ((hT.pow m).mul (gs_mem hS.conj hT.conj n))

private theorem valueAtZero_sub {k : ℕ} (hk : k ≤ 3) {s t : ℂ} (hs : ‖s‖ ≤ ρ) (ht : ‖t‖ ≤ ρ) :
    valueAtZero false waveCoeff 0 k s - valueAtZero false waveCoeff 0 k t
      = (s - t) * ∑' p, sec1 k s t p + conj (s - t) * ∑' p, sec2 k s t p := by
  have a1 := (obs_small false maj_a hs norm_zero_le hk).summable.hasSum
  have a2 := (obs_small false maj_a ht norm_zero_le hk).summable.hasSum
  have b1 := (sec1_small hk hs ht).summable.hasSum.mul_left (s - t)
  have b2 := (sec2_small hk hs ht).summable.hasSum.mul_left (conj (s - t))
  refine (a1.sub a2).unique ((b1.add b2).congr_fun fun p => ?_)
  have h1 := gs_mul s t p.1
  have h2 := gs_mul (conj s) (conj t) p.2
  simp only [family, sec1, sec2, Bool.false_eq_true, ite_false, map_sub]
  linear_combination (-(waveCoeff p.1 p.2) * exponents 0 p ^ k * conj s ^ p.2) * h1
    - (waveCoeff p.1 p.2 * exponents 0 p ^ k * t ^ p.1) * h2

/-! ### The parameter of the wave -/

/-- The preconditioned shooting map. -/
private noncomputable def shootMap (s : ℂ) : ℂ :=
  s - (A1.centre * valueAtZero false waveCoeff 0 1 s +
    A2.centre * valueAtZero false waveCoeff 0 3 s)

private theorem s0_norm : ‖s0.centre‖ ≤ 22433 / 100000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  have := cast_le (of_decide_eq_true (check 10) : s0.re ^ 2 + s0.im ^ 2 ≤ (22433 / 100000) ^ 2)
  push_cast at this
  simp only [ComplexBall.centre]; linarith

private theorem ball_facts {s : ℂ} (h : s ∈ Metric.closedBall s0.centre (del : ℝ)) :
    ‖s‖ ≤ ρ ∧ Mem s sB := by
  rw [mem_closedBall_iff_norm] at h
  refine ⟨?_, h⟩
  have h1 := norm_le_norm_add_norm_sub' s s0.centre
  have h2 := s0_norm
  norm_num [del] at h
  norm_num [ρ]
  linarith

private theorem A1_mem : Mem A1.centre A1 := mem_point A1

private theorem A2_mem : Mem A2.centre A2 := mem_point A2

/-- The shooting map is a contraction with constant `1/2` on the ball. -/
private theorem shootMap_lip {s t : ℂ} (hs : s ∈ Metric.closedBall s0.centre (del : ℝ))
    (ht : t ∈ Metric.closedBall s0.centre (del : ℝ)) :
    dist (shootMap s) (shootMap t) ≤ 1 / 2 * dist s t := by
  obtain ⟨ns, ms⟩ := ball_facts hs
  obtain ⟨nt, mt⟩ := ball_facts ht
  have d1 := (A1_mem.mul (sec1_mem (k := 1) (by norm_num) ns nt ms mt)).add
    (A2_mem.mul (sec1_mem (k := 3) (by norm_num) ns nt ms mt))
  have d2 := (A1_mem.mul (sec2_mem (k := 1) (by norm_num) ns nt ms mt)).add
    (A2_mem.mul (sec2_mem (k := 3) (by norm_num) ns nt ms mt))
  have e1 := ((mem_ofQ (-1)).add d1).norm_le
  have e2 := d2.norm_le
  have e3 := cast_le (of_decide_eq_true (check 9) : (add (ofQ (-1)) d1B).mag + d2B.mag ≤ 1 / 2)
  push_cast at e3
  have h1 := valueAtZero_sub (k := 1) (by norm_num) ns nt
  have h3 := valueAtZero_sub (k := 3) (by norm_num) ns nt
  set P := A1.centre * (∑' p, sec1 1 s t p) + A2.centre * ∑' p, sec1 3 s t p with hP
  set Q := A1.centre * (∑' p, sec2 1 s t p) + A2.centre * ∑' p, sec2 3 s t p with hQ
  have key : shootMap s - shootMap t = -(((-1 : ℚ) + P) * (s - t) + Q * conj (s - t)) := by
    simp only [shootMap, hP, hQ]
    push_cast
    linear_combination (-A1.centre) * h1 - A2.centre * h3
  rw [dist_eq_norm, dist_eq_norm, key, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (add_le_add e1 e2).trans e3

/-- The fixed point of the shooting map, by the library theorem
`exists_solution_of_ball_contraction`. -/
private theorem exists_sigma : ∃ s : ℂ, ‖s‖ ≤ ρ ∧ Mem s sB ∧
    A1.centre * valueAtZero false waveCoeff 0 1 s + A2.centre * valueAtZero false waveCoeff 0 3 s
      = 0 := by
  have hd : (0 : ℝ) ≤ del := by norm_num [del]
  have hc := ball_facts (Metric.mem_closedBall_self (x := s0.centre) hd)
  have m0 : Mem s0.centre s0 := mem_point s0
  have hY : dist (shootMap s0.centre) s0.centre ≤ (del : ℝ) / 2 := by
    have r := ((A1_mem.mul (obs_mem false maj_a ta_mem hc.1 m0 norm_zero_le mem_zero (k := 1)
      (by norm_num))).add (A2_mem.mul (obs_mem false maj_a ta_mem hc.1 m0 norm_zero_le mem_zero
      (k := 3) (by norm_num)))).norm_le
    have h := cast_le (of_decide_eq_true (check 8) : resB.mag ≤ del / 2)
    push_cast at h
    rw [dist_eq_norm, shootMap, sub_sub_cancel_left, norm_neg]
    exact r.trans h
  obtain ⟨s, hs, hP, -⟩ := RadiiPolynomial.exists_solution_of_ball_contraction (T := shootMap)
    (P := fun s => shootMap s = s) hd (by norm_num : (0 : ℝ) ≤ 1 / 2) hY (by linarith)
    (fun x hx y hy => shootMap_lip hx hy) (by norm_num) (fun _ _ h => h) (fun _ _ h => h)
  have hs' := ball_facts (Metric.closedBall_subset_closedBall (by linarith) hs)
  refine ⟨s, hs'.1, hs'.2, ?_⟩
  simpa [shootMap] using hP

/-- The wave family is real: `conj` exchanges the two exponentials. -/
theorem expSum_conj (s : ℂ) (k : ℕ) (x : ℝ) :
    conj (expSum (family false waveCoeff s) (exponents 0) k x)
      = expSum (family false waveCoeff s) (exponents 0) k x := by
  rw [expSum, Complex.conj_tsum, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p => ?_
  obtain ⟨m, n⟩ := p
  simp only [Equiv.prodComm_apply, Prod.swap, expTerm, family, exponents, map_mul, map_pow, map_neg,
    ← Complex.exp_conj, ← waveCoeff_symm, ← exponent_swap, Complex.conj_ofReal, Complex.conj_conj,
    Bool.false_eq_true, ite_false, map_one]
  ring

/-- The `k`-th derivative at `x = 0` is `(-1)^k` times `valueAtZero`. -/
theorem valueAtZero_eq_expSum (wt : Bool) (g : ℕ → ℕ → ℂ) (mu : ℂ) (k : ℕ) (s : ℂ) :
    expSum (family wt g s) (exponents mu) k 0 = (-1) ^ k * valueAtZero wt g mu k s := expSum_zero k

private theorem valueAtZero_conj (s : ℂ) (k : ℕ) :
    conj (valueAtZero false waveCoeff 0 k s) = valueAtZero false waveCoeff 0 k s := by
  have h := expSum_conj s k 0
  rw [valueAtZero_eq_expSum, map_mul, map_pow, map_neg, map_one] at h
  exact mul_left_cancel₀ (pow_ne_zero k (by norm_num)) h

/-- **The manifold parameter.** There is a complex `s` in the ball `sB` at which the first and the
third derivative of the wave vanish at `x = 0`. The second derivative of the wave there is not 0,
and the family weighted by `m` satisfies the two conditions at 0 that `kernel` needs. -/
theorem exists_manifoldParameter : ∃ s : ℂ, ‖s‖ ≤ ρ ∧ Mem s sB ∧
    valueAtZero false waveCoeff 0 1 s = 0 ∧ valueAtZero false waveCoeff 0 3 s = 0 ∧
    valueAtZero false waveCoeff 0 2 s ≠ 0 ∧ valueAtZero true waveCoeff 0 0 s ≠ 0 ∧
    0 < (valueAtZero true waveCoeff 0 1 s * conj (valueAtZero true waveCoeff 0 3 s)).im := by
  obtain ⟨s, hs, hS, h0⟩ := exists_sigma
  have hA := im_neg_of_imNeg A1_mem A2_mem (check 11)
  have h1 := valueAtZero_conj s 1
  have h3 := valueAtZero_conj s 3
  have h0' := congrArg conj h0
  rw [map_add, map_mul, map_mul, h1, h3, map_zero] at h0'
  have hA' : A1.centre * conj A2.centre - conj A1.centre * A2.centre ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this hA
    linarith
  have m : ∀ (wt : Bool) (k : ℕ), k ≤ 3 →
      Mem (valueAtZero wt waveCoeff 0 k s) (obsB wt TA (ofQ 0) k sB) :=
    fun wt k hk => obs_mem wt maj_a ta_mem hs hS norm_zero_le mem_zero hk
  refine ⟨s, hs, hS, ?_, ?_, (m false 2 (by norm_num)).ne_zero (of_decide_eq_true (check 14)),
    (m true 0 (by norm_num)).ne_zero (of_decide_eq_true (check 13)),
    im_pos_of_imPos (m true 1 (by norm_num)) (m true 3 (by norm_num)) (check 12)⟩
  · refine (mul_eq_zero.1 ?_).resolve_left hA'
    linear_combination conj A2.centre * h0 - A2.centre * h0'
  · refine (mul_eq_zero.1 ?_).resolve_left hA'
    linear_combination A1.centre * h0' - conj A1.centre * h0

/-! ### The eigenvalue -/

private theorem E_cont {s : ℂ} (hs : ‖s‖ ≤ ρ) {k : ℕ} (hk : k ≤ 3) :
    ContinuousOn (fun nu => valueAtZero false (eigenCoeff nu) (muRoot nu) k s) JJ := by
  refine continuousOn_tsum (fun p => ?_)
    ((summable_poly_geom 4 (by norm_num) (by norm_num)).mul_left 1500)
    fun p nu hn => obs_small false (eigenCoeff_maj hn) hs (mu_norm_le hn) hk p
  unfold family exponents
  exact ((continuousOn_const.mul (eigenCoeff_cont p.1 p.2)).mul continuousOn_const).mul
    ((exponent_cont p.1 p.2).pow k).continuousOn

/-- **The eigenparameter.** Let `s` be in the ball `sB`, with `|s| ≤ ρ`. There is a `nu` in the
interval at which `d_1 conj d_3` is real, where
`d_k` is, up to sign, the derivative of order `k` at `x = 0` of the eigenfunction series. The sign
of the imaginary part changes between the two ends. Moreover `Im (d_0 conj d_1) < 0`, from which the
eigenfunction is not 0. -/
theorem exists_eigenparameter {s : ℂ} (hs : ‖s‖ ≤ ρ) (hS : Mem s sB) : ∃ nu ∈ JJ,
    (valueAtZero false (eigenCoeff nu) (muRoot nu) 1 s *
      conj (valueAtZero false (eigenCoeff nu) (muRoot nu) 3 s)).im = 0 ∧
    (valueAtZero false (eigenCoeff nu) (muRoot nu) 0 s *
      conj (valueAtZero false (eigenCoeff nu) (muRoot nu) 1 s)).im < 0 := by
  have hLH : (nuL : ℝ) ≤ nuH := by norm_num [nuL, nuH]
  have hL : (nuL : ℝ) ∈ JJ := ⟨le_rfl, hLH⟩
  have hH : (nuH : ℝ) ∈ JJ := ⟨hLH, le_rfl⟩
  have hcont : ContinuousOn (fun nu => (valueAtZero false (eigenCoeff nu) (muRoot nu) 1 s *
      conj (valueAtZero false (eigenCoeff nu) (muRoot nu) 3 s)).im) JJ :=
    Complex.continuous_im.comp_continuousOn ((E_cont hs (by norm_num)).mul
      (Complex.continuous_conj.comp_continuousOn (E_cont hs (by norm_num))))
  have qL : Mem ((nuL : ℝ) : ℂ) (ofQ nuL) := by simpa using mem_ofQ nuL
  have qH : Mem ((nuH : ℝ) : ℂ) (ofQ nuH) := by simpa using mem_ofQ nuH
  have bL : Mem (muRoot nuL) muLo.ball := muRoot_mem (check 1) le_rfl le_rfl
  have bH : Mem (muRoot nuH) muHi.ball := muRoot_mem (check 2) le_rfl le_rfl
  have mL : ∀ k ≤ 3, Mem (valueAtZero false (eigenCoeff nuL) (muRoot nuL) k s)
      (obsB false TLo muLo.ball k sB) := fun k hk =>
    obs_mem false (eigenCoeff_maj hL)
      (fun m n h => eigenCoeff_mem qL bL (check 5) _ m n rfl h) hs hS
      (mu_norm_le hL) bL hk
  have mH : ∀ k ≤ 3, Mem (valueAtZero false (eigenCoeff nuH) (muRoot nuH) k s)
      (obsB false THi muHi.ball k sB) := fun k hk =>
    obs_mem false (eigenCoeff_maj hH)
      (fun m n h => eigenCoeff_mem qH bH (check 6) _ m n rfl h) hs hS
      (mu_norm_le hH) bH hk
  have sL := im_neg_of_imNeg (mL 1 (by norm_num)) (mL 3 (by norm_num)) (check 15)
  have sH := im_pos_of_imPos (mH 1 (by norm_num)) (mH 3 (by norm_num)) (check 16)
  obtain ⟨nu, hn, h0⟩ := intermediate_value_Icc hLH hcont ⟨sL.le, sH.le⟩
  have mW : ∀ k ≤ 3, Mem (valueAtZero false (eigenCoeff nu) (muRoot nu) k s)
      (obsB false TW muWide.ball k sB) :=
    fun k hk => obs_mem false (eigenCoeff_maj hn) (fun m n h => eigenCoeff_mem_wide hn h) hs hS
      (mu_norm_le hn) (mu_mem_wide hn) hk
  exact ⟨nu, hn, h0, im_neg_of_imNeg (mW 0 (by norm_num)) (mW 1 (by norm_num)) (check 17)⟩

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
