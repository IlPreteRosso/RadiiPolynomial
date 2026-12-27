import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Statement
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Zero

/-!
# A renormalization operator for Lorenz maps: the two functional identities

Björn Winckler, *A renormalization fixed point for Lorenz maps*, arXiv:0908.0723v2 (14 March 2010).

`lorenz_renormalization_identities` reads the zero of `G` as a statement about functions: evaluation
at a point of the disk is an algebra homomorphism and commutes with substitution (`eval_comp`), and
the domain conditions are the norm bounds of the arguments (`abs_arg_le`).
-/

noncomputable section

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

open RadiiPolynomial l1Weighted

/-! ### Values of expressions at a point of the disk -/

/-- Real value of an expression at the point `w`. -/
def evalR (x : Y) (w : ℝ) : E → ℝ
  | .con q => q
  | .X => w
  | .add a b => evalR x w a + evalR x w b
  | .smul q a => q * evalR x w a
  | .mul a b => evalR x w a * evalR x w b
  | .sq a => evalR x w a * evalR x w a
  | .app i a => eval (pr i x) (evalR x w a)

section Values

variable {r : ℚ} {x : Y} {w : ℝ}

theorem eval_val (hx : Near cen r x) (hw : |w| ≤ 1) (e : E) (he : ok cen r e = true) :
    eval (val x e) w = evalR x w e := by
  have hw' : ‖w‖ ≤ (one' : ℝ) := hw
  have h (F : A) : eval F w = aeval_of_norm_le one' w hw' F :=
    (aeval_of_norm_le_apply_real (ν := one') w hw' F).symm
  induction e with
  | con q => rw [h, val, map_smul, map_one, evalR, smul_eq_mul, mul_one]
  | X => rw [h]; exact aeval_of_norm_le_gen one' w hw'
  | add a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    rw [h, val, map_add, ← h, ← h, iha he.1, ihb he.2]; rfl
  | smul q a ih => rw [h, val, map_smul, ← h, ih he]; rfl
  | mul a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    rw [h, val, map_mul, ← h, ← h, iha he.1, ihb he.2]; rfl
  | sq a ih => rw [h, val, map_mul, ← h, ih he]; rfl
  | app i a ih =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at he
    have h1 := (mem_encl hx a he.1).norm_le norm_Xg
    rw [val, eval_comp (h1.trans (mag_cast_lt he.2).le) hw, ih he.1]; rfl

theorem abs_evalR_le (hx : Near cen r x) (hw : |w| ≤ 1) (e : E) (he : ok cen r e = true) :
    |evalR x w e| ≤ (mag (encl cen r e) : ℝ) := by
  rw [← eval_val hx hw e he]
  exact (abs_eval_le _ hw).trans ((mem_encl hx e he).norm_le norm_Xg)

/-- The argument of a substitution stays in the disk. -/
theorem abs_arg_le (hx : Near cen r x) (hw : |w| ≤ 1) {i : Fin 2} {a : E}
    (he : ok cen r (.app i a) = true) : |evalR x w a| ≤ 1 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at he
  exact (abs_evalR_le hx hw a he.1).trans (mag_cast_lt he.2).le

/-! ### The two equations at a point -/

theorem res_zero (hG : G x = 0) (i : Fin 2) : val x eL * pr i x = sh i (val x (eR i)) := by
  have h := congrArg (pr i) hG
  rw [G, map_sum, Finset.sum_congr rfl fun j _ => pr_inj i j _, map_zero] at h
  simpa [res, sub_eq_zero] using h

variable (hx : Near cen rad x)
include hx

theorem lam_eq (hw : |w| ≤ 1) : eval (val x eL) w = evalR x 0 eL := by
  rw [eval_val hx hw eL (okAll_iff c_ok).1]
  simp only [eL, evalR]

theorem lam_bound : |evalR x 0 eL - (lam0 : ℝ)| ≤ 1 / 100 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 := ((mem_encl hx eL (okAll_iff c_ok).1).add (Mem.con (X := Xg) (-lam0))).norm_le norm_Xg
  have h2 := (abs_eval_le (ν := one') _ h0).trans h1
  have h3 : eval (val x eL + ((-lam0 : ℚ) : ℝ) • (1 : A)) 0 = evalR x 0 eL - (lam0 : ℝ) := by
    rw [← lam_eq hx h0, eval_at_zero, eval_at_zero, add_toSeq, smul_toSeq, one_toSeq_eq]
    push_cast; simp [sub_eq_add_neg]
  rw [h3] at h2
  have h4 : ((mag (badd (encl cen rad eL) ⟨[-lam0], 0⟩) : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) :=
    Rat.cast_le.mpr c_lam
  exact h2.trans (h4.trans (by norm_num))

theorem eq_left (hG : G x = 0) (hw : |w| ≤ 1) :
    evalR x 0 eL * eval (pr 0 x) w = evalR x w eR1 := by
  have h := congrArg (fun F : A => eval F w) (res_zero hG 0)
  have h1 : sh 0 (val x (eR 0)) = val x eR1 := rfl
  change eval (val x eL * pr 0 x) w = eval (sh 0 (val x (eR 0))) w at h
  rw [h1, ← eval_mul (ν := one') _ _ hw, lam_eq hx hw,
    eval_val hx hw eR1 ((okAll_iff c_ok).2 0)] at h
  exact h

theorem eq_right (hG : G x = 0) (hw : |w| ≤ 1) :
    w * (evalR x 0 eL * eval (pr 1 x) w) = 2 * (evalR x w eR2 - evalR x 0 eR2) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : sh 1 (val x (eR 1)) = (2 : ℝ) • shift (val x eR2) := rfl
  have h2 : Xg * (val x eL * pr 1 x) =
      (2 : ℝ) • (val x eR2 - toSeq (val x eR2) 0 • (1 : A)) := by
    rw [res_zero hG 1, h1, mul_smul_comm, X_mul_shift]
  have hw' : ‖w‖ ≤ (one' : ℝ) := hw
  have h (F : A) : aeval_of_norm_le one' w hw' F = eval F w :=
    aeval_of_norm_le_apply_real (ν := one') w hw' F
  have h3 := congrArg (aeval_of_norm_le one' w hw') h2
  have h4 : aeval_of_norm_le one' w hw' Xg = w := aeval_of_norm_le_gen one' w hw'
  have hR := (okAll_iff c_ok).2 1
  rw [map_mul, map_mul, map_smul, map_sub, map_smul, map_one, h4, h, h, h, lam_eq hx hw,
    eval_val hx hw eR2 hR, ← eval_at_zero, eval_val hx h0 eR2 hR] at h3
  simpa using h3

/-! ### The coefficients and the statement -/

omit hx in
theorem toSeq_ev (l : List ℚ) (k : ℕ) : toSeq (ev Xg l) k = ((l.getD k 0 : ℚ) : ℝ) := by
  induction l generalizing k with
  | nil =>
    show toSeq (0 : A) k = ((0 : ℚ) : ℝ)
    rw [Rat.cast_zero]
    exact map_zero (toSeq_CLM (ν := one') k)
  | cons a l ih =>
    have h1 : toSeq (Xg * ev Xg l) k = if k = 0 then 0 else ((l.getD (k - 1) 0 : ℚ) : ℝ) := by
      have h2 := toSeq_mul_single (ν := one') (ev Xg l) 1 k
      rw [show l1Weighted.single (ν := one') 1 1 = Xg from single_eq_lpOneAlg_single 1 1] at h2
      rw [mul_comm]
      refine h2.trans ?_
      cases k with
      | zero => simp
      | succ k => rw [ih]; simp
    rw [ev, add_toSeq, smul_toSeq, one_toSeq_eq, h1]
    cases k <;> simp

theorem dist_le (i : Fin 2) : Summable (fun k => |toSeq (pr i x) k|) ∧
    ∑' k, |toSeq (pr i x) k - (((refL i).getD k 0 : ℚ) : ℝ)| ≤ 1 / 20000 := by
  constructor
  · simpa [coe_one'] using summable_weighted (pr i x)
  · have h1 : ∑' k, |toSeq (pr i x) k - (((refL i).getD k 0 : ℚ) : ℝ)| =
        ‖pr i x - ev Xg (refL i)‖ := by
      rw [l1Weighted.norm_eq_tsum]
      exact tsum_congr fun k => by
        have h : (one' : ℝ) ^ k = 1 := by rw [coe_one', one_pow]
        rw [sub_toSeq, toSeq_ev, h, mul_one]
    have h2 := norm_ev_le norm_Xg (padd (cen i) (psmul (-1) (refL i)))
    rw [ev_padd, ev_psmul, Rat.cast_neg, Rat.cast_one, neg_one_smul, ← sub_eq_add_neg] at h2
    rw [h1]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ev Xg (cen i)) _).trans
      ((add_le_add (hx i) h2).trans ?_)
    have h3 : ((l1 (padd (cen i) (psmul (-1) (refL i))) + rad : ℚ) : ℝ) ≤ ((1 / 20000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (c_dist i)
    rw [Rat.cast_add, add_comm] at h3
    exact h3.trans (by norm_num)

end Values

theorem a0_eq (k : ℕ) : a0 k = (refL 0).getD k 0 := by
  by_cases hk : k < 10
  · interval_cases k <;> rfl
  · rw [a0, dite_eq_right hk, List.getD_eq_default]
    exact not_lt.mp hk

theorem b0_eq (k : ℕ) : b0 k = (refL 1).getD k 0 := by
  by_cases hk : k < 10
  · interval_cases k <;> rfl
  · rw [b0, dite_eq_right hk, List.getD_eq_default]
    exact not_lt.mp hk

/-- **Two functional identities for the renormalization operator of Lorenz maps.** For the operator
printed in Björn Winckler, arXiv:0908.0723v2, page 10 (Section 5.1), in the coordinates and the
`ℓ¹` norm of Section 5.2, with the critical exponent 2: there are a real number `lam` and two
absolutely summable real sequences `a`, `b` such that `f = f a` and `g = g b` satisfy
`lam = -f(f(-1))`, `lam f(x) = g(f(lam x))` for `x ∈ [-1, 0]` and `lam g(x) = f(f(g(lam x)))` for
`x ∈ [0, f(0)]`. Every point at which a series is evaluated lies in its closed disk, `0 < lam < 1`,
and `(a, b)` is within `1/10000` of the twenty decimals `a0`, `b0`. The decimals, the bound
`1/10000` and the condition `0 < lam < 1` are chosen by this example and are not in the paper.

The statement is about these two identities only. Theorem 2.11 of the paper has more: `(f, g)` is
there a Lorenz map, its renormalization is a first-return map of the stated type, and the fixed
point is hyperbolic. None of this is proved here. Uniqueness, Theorem 5.3 (its ball has a centre
that is not printed as numbers), the eigenvalues of Remark 5.4, the consequences of Section 3 and
Conjecture 2.10 are also out of scope. -/
theorem lorenz_renormalization_identities : ∃ (lam : ℝ) (a b : ℕ → ℝ),
    Summable (fun k => |a k|) ∧ Summable (fun k => |b k|) ∧
    IsScale lam a ∧ FixedLeft lam a b ∧ FixedRight lam a b ∧
    0 < lam ∧ lam < 1 ∧
    (∑' k : ℕ, |a k - (a0 k : ℝ)|) + (∑' k : ℕ, |b k - (b0 k : ℝ)|) ≤ (err : ℝ) := by
  obtain ⟨x, hx, hG⟩ := exists_zero
  set F := eval (pr 0 x) with hF
  set H := eval (pr 1 x) with hH
  set lam := evalR x 0 eL with hlam
  have hphi (z : ℝ) : phi (toSeq (pr 0 x)) z = F (5 / 11 * (z - 1)) := by
    rw [phi, hF, show 5 / 11 * (z - 1) = (z - 1) / ((s : ℚ) : ℝ) by norm_num [s]; ring]; rfl
  have hpsi (z : ℝ) : psi (toSeq (pr 1 x)) z = -1 + z * H (2 * z) := by
    rw [psi, hH, show 2 * z = z / ((t : ℚ) : ℝ) by norm_num [t]; ring]; rfl
  have hok := okAll_iff c_ok
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hq : |5 / 11 * (F 0 * F 0 + -1)| ≤ 1 := by
    have h := abs_arg_le hx h0 (i := 0) (show ok cen rad (.app 0 _) = true from hok.1)
    simpa [evalR, sInv] using h
  have hlamF : lam = -F (5 / 11 * (F 0 * F 0 + -1)) := by
    simp [hlam, eL, evalR, sInv, hF]
  have hb := abs_le.mp (lam_bound hx)
  have hl0 : 0 < lam := by have := hb.1; norm_num [lam0] at this; linarith
  have hl1 : lam < 1 := by have := hb.2; norm_num [lam0] at this; linarith
  have hd0 := dist_le hx 0
  have hd1 := dist_le hx 1
  refine ⟨lam, toSeq (pr 0 x), toSeq (pr 1 x), hd0.1, hd1.1, ⟨?_, ?_, ?_⟩, ?_, ?_, hl0, hl1, ?_⟩
  · norm_num [InDomF, s]
  · simp only [InDomF, f, hphi, s]
    norm_num
    rw [abs_mul, show |(5 / 11 : ℝ)| = 5 / 11 by norm_num] at hq
    rw [show F 0 ^ 2 - 1 = F 0 * F 0 + -1 by ring]
    linarith
  · simp only [f, hphi]
    norm_num
    rw [hlamF]
    congr 2
    ring
  · intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hy0 := sq_nonneg y
    have hly : (lam * y) ^ 2 ≤ 1 := by
      rw [mul_pow]; exact (mul_le_of_le_one_left hy0 (pow_le_one₀ hl0.le hl1.le)).trans hy2
    have hw : |5 / 11 * (y ^ 2 - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdom : |2 * (F (5 / 11 * ((lam * y) ^ 2 - 1))) ^ 2| ≤ 1 ∧
        lam * F (5 / 11 * (y ^ 2 - 1)) = -1 + (F (5 / 11 * ((lam * y) ^ 2 - 1))) ^ 2 *
          H (2 * (F (5 / 11 * ((lam * y) ^ 2 - 1))) ^ 2) := by
      have hpf : evalR x (5 / 11 * (y ^ 2 - 1)) ePf = 5 / 11 * ((lam * y) ^ 2 - 1) := by
        have : evalR x (5 / 11 * (y ^ 2 - 1)) eL = lam := rfl
        simp only [ePf, evalR, this, sInv]
        push_cast; ring
      have h1 := eq_left hx hG hw
      have hR1 : ok cen rad eR1 = true := hok.2 0
      have hf3 : ok cen rad (.app 1 eF3) = true := by
        simp only [eR1, ok, Bool.and_eq_true] at hR1 ⊢
        exact hR1.2.2
      have h2 := abs_arg_le hx hw hf3
      simp only [eF3, eF2, evalR, hpf] at h2
      simp only [eR1, eF3, eF2, evalR, hpf] at h1
      push_cast at h1 h2
      rw [pow_two (F _)]
      exact ⟨h2, h1⟩
    simp only [InDomF, InDomG, f, g, hphi, hpsi, s, t]
    push_cast
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith [sq_nonneg (lam * y)], by linarith⟩, ?_, hdom.2⟩
    have h3 := hdom.1
    rw [abs_mul, abs_two] at h3
    linarith
  · intro y hy
    have hf0 : f (toSeq (pr 0 x)) 0 ≤ 7 / 10 := by
      have h1 := abs_evalR_le hx h0 eF0 c_f0.1
      have h2 : (mag (encl cen rad eF0) : ℝ) ≤ 7 / 10 := by
        have h := c_f0.2
        have h' : ((mag (encl cen rad eF0) : ℚ) : ℝ) ≤ ((7 / 10 : ℚ) : ℝ) := Rat.cast_le.mpr h
        simpa using h'
      have h3 : evalR x 0 eF0 = f (toSeq (pr 0 x)) 0 := by
        simp only [f, hphi, eF0, evalR, sInv, hF]
        norm_num
      rw [h3] at h1
      exact (le_abs_self _).trans (h1.trans h2)
    have hy0 := sq_nonneg y
    have hy1 : y ^ 2 ≤ 1 / 2 := by nlinarith [hy.1, hy.2]
    have hly : (lam * y) ^ 2 ≤ 1 / 2 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_left hy0 (pow_le_one₀ hl0.le hl1.le)).trans hy1
    have hw : |2 * y ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    set P := -1 + (lam * y) ^ 2 * H (2 * (lam * y) ^ 2) with hP
    have hpsiR : evalR x (2 * y ^ 2) ePsi = P := by
      have : evalR x (2 * y ^ 2) eL = lam := rfl
      simp only [ePsi, ePg, evalR, this, tR, hP, hH]
      push_cast
      rw [show lam * lam * (2 * y ^ 2) = 2 * (lam * y) ^ 2 by ring]
      ring
    have hR2 : ok cen rad eR2 = true := hok.2 1
    have hg3 : ok cen rad (.app 0 eG3) = true := by
      simp only [eR2, eG5, ok, Bool.and_eq_true] at hR2 ⊢
      exact hR2.1.1
    have h1 := abs_arg_le hx hw hg3
    have h2 := abs_arg_le hx hw (show ok cen rad (.app 0 eG5) = true from hR2)
    have h3 := eq_right hx hG hw
    have h4 : evalR x 0 eR2 = -lam := by
      rw [hlamF]
      simp [eR2, eG5, eG3, ePsi, ePg, evalR, sInv, tR, hF]
    rw [h4] at h3
    simp only [eG3, evalR, hpsiR, sInv] at h1
    simp only [eG5, eG3, evalR, hpsiR, sInv] at h2
    simp only [eR2, eG5, eG3, evalR, hpsiR, sInv] at h3
    push_cast at h1 h2 h3
    rw [show P * P + -1 = P ^ 2 - 1 by ring] at h1 h2 h3
    set Q := F (5 / 11 * (P ^ 2 - 1)) with hQ
    change |5 / 11 * (Q * Q + -1)| ≤ 1 at h2
    simp only [InDomF, InDomG, f, g, hphi, hpsi, s, t, ← hP, ← hQ]
    push_cast
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith [sq_nonneg (lam * y)], by linarith⟩, ?_, ?_, ?_⟩
    · rw [abs_mul, show |(5 / 11 : ℝ)| = 5 / 11 by norm_num] at h1
      linarith
    · rw [abs_mul,
        show |(5 / 11 : ℝ)| = 5 / 11 by norm_num] at h2
      rw [show Q ^ 2 - 1 = Q * Q + -1 by ring]
      linarith
    · have h5 : F (5 / 11 * (Q * Q + -1)) = F (5 / 11 * (Q ^ 2 - 1)) := by
        rw [show Q * Q + -1 = Q ^ 2 - 1 by ring]
      change 2 * y ^ 2 * (lam * H (2 * y ^ 2)) = 2 * (F (5 / 11 * (Q * Q + -1)) - -lam) at h3
      rw [h5] at h3
      linarith
  · simp only [a0_eq, b0_eq]
    refine (add_le_add hd0.2 hd1.2).trans ?_
    norm_num [err]

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
