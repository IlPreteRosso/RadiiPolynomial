import Mathlib.Topology.Algebra.Monoid
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Coefficients

/-!
# An even solitary wave of the Kawahara equation: the majorant in every degree

`‖waveCoeff m n‖` and `‖eigenCoeff nu m n‖` are at most `20 * 0.46 ^ (m + n)`: up to degree 20 by
the tables, beyond it from the recursions and the growth of the characteristic polynomial. Also
here: the symmetry of the coefficients of the wave and the continuity of `eigenCoeff nu m n` in
`nu`.
-/

open Finset ComplexConjugate

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

open ComplexBall

/-! ### Size of the exponents -/

theorem cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

private theorem re_ge {z : ℂ} {B : ComplexBall} (h : Mem z B) : (B.re : ℝ) - B.r ≤ z.re := by
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
  simp only [Complex.sub_re, ComplexBall.centre] at h2
  linarith

private theorem norm_le_of_sq {z : ℂ} {B : ComplexBall} {q : ℚ} (h : Mem z B) (hq : 0 ≤ q)
    (h1 : B.re ^ 2 + B.im ^ 2 ≤ q ^ 2) (h2 : B.r ≤ 1 / 100) : ‖z‖ ≤ q + 1 / 100 := by
  have h3 : ‖B.centre‖ ≤ q := by
    apply le_of_sq_le_sq _ (by exact_mod_cast hq)
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : (B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by exact_mod_cast h1
    simp only [ComplexBall.centre]; linarith
  have h4 := norm_le_norm_add_norm_sub' z B.centre
  have h5 := cast_le h2
  push_cast at h5
  unfold Mem at h
  linarith

theorem lam_re_ge : (14 / 10 : ℝ) ≤ lamRoot.re := by
  have h' := cast_le (of_decide_eq_true (check 18) : (14 / 10 : ℚ) ≤ lamB.re - lamB.r)
  push_cast at h'
  exact h'.trans (re_ge lam_mem)

private theorem lam_norm_le : ‖lamRoot‖ ≤ 19 / 10 := by
  have := norm_le_of_sq (q := 189 / 100) lam_mem (by norm_num) (of_decide_eq_true (check 19))
    (of_decide_eq_true (check 20))
  push_cast at this; linarith

theorem mu_norm_le {nu : ℝ} (h : nu ∈ JJ) : ‖muRoot nu‖ ≤ 23 / 10 := by
  have := norm_le_of_sq (q := 228 / 100) (mu_mem_wide h) (by norm_num)
    (of_decide_eq_true (check 21))
    (of_decide_eq_true (check 22))
  push_cast at this; linarith

theorem mu_re_ge {nu : ℝ} (h : nu ∈ JJ) : 1 ≤ (muRoot nu).re := by
  have h' := cast_le (of_decide_eq_true (check 23) : (1 : ℚ) ≤ muWide.ball.re - muWide.ball.r)
  push_cast at h'
  exact h'.trans (re_ge (mu_mem_wide h))

theorem JJ_le {nu : ℝ} (h : nu ∈ JJ) : -2 ≤ nu ∧ nu ≤ 0 := by
  have h1 := h.1
  have h2 := h.2
  norm_num [nuL, nuH] at h1 h2
  constructor <;> linarith

theorem exponent_re (mu : ℂ) (m n : ℕ) : (exponent mu m n).re = mu.re + (m + n) * lamRoot.re := by
  simp [exponent]; ring

theorem exponent_norm' {mu : ℂ} (h : ‖mu‖ ≤ 23 / 10) (m n : ℕ) :
    ‖exponent mu m n‖ ≤ 23 / 10 + 19 / 10 * ((m : ℝ) + n) := by
  have hl := lam_norm_le
  have h1 : ‖(m : ℂ) * lamRoot‖ ≤ m * (19 / 10) := by
    rw [norm_mul, Complex.norm_natCast]; gcongr
  have h2 : ‖(n : ℂ) * conj lamRoot‖ ≤ n * (19 / 10) := by
    rw [norm_mul, Complex.norm_natCast, RCLike.norm_conj]; gcongr
  have h3 := norm_add_le mu ((m : ℂ) * lamRoot + n * conj lamRoot)
  have h4 := norm_add_le ((m : ℂ) * lamRoot) (n * conj lamRoot)
  unfold exponent
  linarith

theorem exponent_norm {mu : ℂ} (h : ‖mu‖ ≤ 23 / 10) (m n : ℕ) :
    ‖exponent mu m n‖ ≤ 23 / 10 * ((m : ℝ) + n + 1) := by
  have h1 := exponent_norm' h m n
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private theorem Q_low {nu : ℝ} {mu : ℂ} (h1 : -2 ≤ nu) (h2 : nu ≤ 0) (hmu : 0 ≤ mu.re) {m n : ℕ}
    (hd : 21 ≤ m + n) : 75 * ((m : ℝ) + n + 2) ^ 2 ≤ ‖symbol nu (exponent mu m n)‖ := by
  set z := exponent mu m n with hz
  have hd' : (21 : ℝ) ≤ (m : ℝ) + n := by exact_mod_cast hd
  have hre : 14 / 10 * ((m : ℝ) + n) ≤ ‖z‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm z))
    rw [hz, exponent_re]
    nlinarith [lam_re_ge]
  have e : (l2 : ℂ) * z ^ 4 = symbol nu z + ((l1 : ℂ) * z ^ 2 - ((1 - nu : ℝ) : ℂ)) := by
    unfold symbol; push_cast; ring
  have h3 := norm_add_le (symbol nu z) ((l1 : ℂ) * z ^ 2 - ((1 - nu : ℝ) : ℂ))
  have h4 := norm_sub_le ((l1 : ℂ) * z ^ 2) ((1 - nu : ℝ) : ℂ)
  have h5 : ‖((1 - nu : ℝ) : ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have n1 : ‖(l1 : ℂ)‖ = 1 / 12 := by norm_num [l1]
  have n2 : ‖(l2 : ℂ)‖ = 239 / 2880 := by norm_num [l2]
  rw [← e, norm_mul, norm_pow, n2] at h3
  rw [norm_mul, norm_pow, n1] at h4
  set d := (m : ℝ) + n
  have h6 : 196 / 100 * d ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h7 : 441 ≤ d ^ 2 := by nlinarith
  have h8 : ‖z‖ ^ 4 = ‖z‖ ^ 2 * ‖z‖ ^ 2 := by ring
  rw [h8] at h3
  generalize ‖z‖ ^ 2 = w at *
  have h9 : 864 * w ≤ w * w := by nlinarith
  nlinarith

/-! ### The majorant -/

private theorem guardedConv_bound {lin : Bool} {f g : ℕ → ℕ → ℂ} {m n : ℕ}
    (hf : ∀ i j, i ≤ m → j ≤ n → ¬ (i + j = 0 ∨ (lin = false ∧ i + j = m + n)) →
      ‖f i j‖ ≤ 20 * (46 / 100 : ℝ) ^ (i + j))
    (hg : ∀ i j, i ≤ m → j ≤ n → ¬ (i + j = 0 ∨ (lin = false ∧ i + j = m + n)) →
      ‖g (m - i) (n - j)‖ ≤ 20 * (46 / 100 : ℝ) ^ (m - i + (n - j))) :
    ‖guardedConv lin f g m n‖ ≤ ((m : ℝ) + 1) * ((n + 1) * (400 * (46 / 100) ^ (m + n))) := by
  have key : ∀ i ∈ range (m + 1), ‖∑ j ∈ range (n + 1),
      (if i + j = 0 ∨ (lin = false ∧ i + j = m + n)
      then 0 else f i j * g (m - i) (n - j))‖ ≤ (n + 1) * (400 * (46 / 100 : ℝ) ^ (m + n)) := by
    intro i hi
    rw [mem_range] at hi
    refine (norm_sum_le_of_le _ (n := fun _ => 400 * (46 / 100 : ℝ) ^ (m + n)) fun j hj => ?_).trans
      (by simp)
    rw [mem_range] at hj
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [norm_mul]
      refine (mul_le_mul (hf i j (by omega) (by omega) h) (hg i j (by omega) (by omega) h)
        (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [show m + n = (i + j) + (m - i + (n - j)) by omega, pow_add]
      ring
  exact (norm_sum_le_of_le _ key).trans (by simp)

private theorem maj_step {k S Q x : ℂ} {m n : ℕ} (hk : ‖k‖ ≤ 15) (h : Q * x = -k * S)
    (hQ : 75 * ((m : ℝ) + n + 2) ^ 2 ≤ ‖Q‖)
    (hS : ‖S‖ ≤ ((m : ℝ) + 1) * ((n + 1) * (400 * (46 / 100) ^ (m + n)))) :
    ‖x‖ ≤ 20 * (46 / 100) ^ (m + n) := by
  have h1 : ‖Q‖ * ‖x‖ = ‖k‖ * ‖S‖ := by rw [← norm_mul, h, norm_mul, norm_neg]
  set p : ℝ := (46 / 100) ^ (m + n)
  have hp : 0 < p := by positivity
  have h2 : ‖k‖ * ‖S‖ ≤ 15 * (((m : ℝ) + 1) * ((n + 1) * (400 * p))) := by gcongr
  have h3 : 300 * (((m : ℝ) + 1) * (n + 1)) ≤ ‖Q‖ := by
    refine le_trans ?_ hQ
    nlinarith [sq_nonneg ((m : ℝ) - n)]
  have h4 : (0 : ℝ) < 300 * (((m : ℝ) + 1) * (n + 1)) := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
  linarith

private theorem mag_le {x : ℂ} {t : ComplexBall} {d : ℕ} (h : Mem x t)
    (h' : t.mag ≤ majorantConstant * majorantRatio ^ d) :
    ‖x‖ ≤ 20 * (46 / 100) ^ d := by
  refine h.norm_le.trans ?_
  have : (t.mag : ℝ) ≤ (majorantConstant : ℝ) * (majorantRatio : ℝ) ^ d := by exact_mod_cast h'
  refine this.trans (le_of_eq ?_)
  norm_num [majorantConstant, majorantRatio]

theorem QA_ne {m n : ℕ} (h : 2 ≤ m + n) : symbol 0 (exponent 0 m n) ≠ 0 := by
  by_cases hN : m + n ≤ truncationDegree
  · have hs := (waveCoeff_step h hN).1
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact (symbol_mem mem_real_zero mem_zero m n).ne_zero hs.1
  · have := Q_low (nu := 0) (mu := 0) (by norm_num) le_rfl (by simp) (m := m) (n := n)
      (by unfold truncationDegree at hN; omega)
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) this)

theorem QC_ne {nu : ℝ} (hn : nu ∈ JJ) {m n : ℕ} (h : m + n ≠ 0) :
    symbol nu (exponent (muRoot nu) m n) ≠ 0 := by
  by_cases hN : m + n ≤ truncationDegree
  · exact symbolC_ne (nu_mem_wide hn) (mu_mem_wide hn) (check 7) h hN
  · have := Q_low (JJ_le hn).1 (JJ_le hn).2 (zero_le_one.trans (mu_re_ge hn)) (m := m) (n := n)
      (by unfold truncationDegree at hN; omega)
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) this)

/-- The majorant of the coefficients of the wave, in every degree. -/
theorem waveCoeff_maj (m n : ℕ) : ‖waveCoeff m n‖ ≤ 20 * (46 / 100) ^ (m + n) := by
  induction hd : m + n using Nat.strong_induction_on generalizing m n with
  | _ d ih =>
    subst hd
    by_cases hN : m + n ≤ truncationDegree
    · rcases Nat.lt_trichotomy (m + n) 1 with h | h | h
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        rw [waveCoeff_zero]; simp
      · rw [waveCoeff_one h, h]; norm_num
      · exact mag_le (waveCoeff_mem _ m n rfl hN) (waveCoeff_step h hN).2
    · unfold truncationDegree at hN
      refine maj_step (k := ((15 / 2 : ℚ) : ℂ)) (by norm_num)
        (waveCoeff_rec (by omega) (QA_ne (by omega)))
        (Q_low (by norm_num) le_rfl (by simp) (by omega)) (guardedConv_bound ?_ ?_)
      · intro i j _ _ hg
        exact ih (i + j) (by simp at hg; omega) i j rfl
      · intro i j _ _ hg
        exact ih _ (by simp at hg; omega) _ _ rfl

/-- The majorant of the coefficients of the eigenfunction, in every degree, for `nu` in the
interval. -/
theorem eigenCoeff_maj {nu : ℝ} (hn : nu ∈ JJ) (m n : ℕ) :
    ‖eigenCoeff nu m n‖ ≤ 20 * (46 / 100) ^ (m + n) := by
  induction hd : m + n using Nat.strong_induction_on generalizing m n with
  | _ d ih =>
    subst hd
    by_cases hN : m + n ≤ truncationDegree
    · by_cases h : m + n = 0
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        rw [eigenCoeff_zero]; norm_num
      · exact mag_le (eigenCoeff_mem_wide hn hN) (eigenCoeff_step (check 7) h hN).2
    · unfold truncationDegree at hN
      refine maj_step (k := ((15 : ℚ) : ℂ)) (by norm_num)
        (eigenCoeff_rec (by omega) (QC_ne hn (by omega)))
        (Q_low (JJ_le hn).1 (JJ_le hn).2 (zero_le_one.trans (mu_re_ge hn)) (by omega))
        (guardedConv_bound (fun i j _ _ _ => waveCoeff_maj i j) ?_)
      intro i j _ _ hg
      exact ih _ (by simp at hg; omega) _ _ rfl

/-! ### Symmetry of the wave -/

theorem exponent_swap (m n : ℕ) : exponent 0 n m = conj (exponent 0 m n) := by
  simp [exponent]; ring

theorem symbol_conj (z : ℂ) : symbol 0 (conj z) = conj (symbol 0 z) := by simp [symbol]

/-- The coefficients at `(m, n)` and `(n, m)` are conjugate, so the wave is real. -/
theorem waveCoeff_symm (m n : ℕ) : waveCoeff n m = conj (waveCoeff m n) := by
  induction hd : m + n using Nat.strong_induction_on generalizing m n with
  | _ d ih =>
    subst hd
    rcases Nat.lt_trichotomy (m + n) 1 with h | h | h
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      simp [waveCoeff_zero]
    · rw [waveCoeff_one h, waveCoeff_one (by omega)]; simp
    · have h1 := waveCoeff_rec h (QA_ne h)
      have h2 := waveCoeff_rec (m := n) (n := m) (by omega) (QA_ne (by omega))
      have hg : guardedConv false waveCoeff waveCoeff n m
          = conj (guardedConv false waveCoeff waveCoeff m n) := by
        unfold guardedConv
        rw [map_sum, sum_comm]
        refine sum_congr rfl fun i hi => ?_
        rw [map_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hi hj
        by_cases h' : i + j = 0 ∨ i + j = m + n
        · rw [ite_eq_left (by simp; omega), ite_eq_left (by simpa using h'), map_zero]
        · rw [ite_eq_right (by simp; omega), ite_eq_right (by simpa using h'), map_mul,
            ih (i + j) (by omega) i j rfl, ih _ (by omega) (m - i) (n - j) rfl]
      have h3 := QA_ne (m := n) (n := m) (by omega)
      apply mul_left_cancel₀ h3
      rw [h2, hg, exponent_swap, symbol_conj, ← map_mul, h1, map_mul, map_neg, map_ratCast]

/-! ### Continuity of the eigenfunction in `nu` -/

private theorem muRoot_cont : Continuous muRoot := by
  have : muRoot = fun nu => ((√((Mr nu + (X0 : ℝ)) / 2) : ℝ) : ℂ)
      + ((√((Mr nu - (X0 : ℝ)) / 2) : ℝ) : ℂ) * Complex.I := by
    funext nu; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  unfold Mr
  fun_prop

theorem exponent_cont (m n : ℕ) : Continuous fun nu => exponent (muRoot nu) m n := by
  unfold exponent; exact muRoot_cont.add continuous_const

theorem eigenCoeff_cont (m n : ℕ) : ContinuousOn (fun nu => eigenCoeff nu m n) JJ := by
  induction hd : m + n using Nat.strong_induction_on generalizing m n with
  | _ d ih =>
    subst hd
    by_cases h : m + n = 0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      simp only [eigenCoeff_zero]; exact continuousOn_const
    · have hQ : Continuous fun nu : ℝ => symbol nu (exponent (muRoot nu) m n) := by
        have := exponent_cont m n
        unfold symbol; fun_prop
      have hg : ContinuousOn (fun nu => guardedConv true waveCoeff (eigenCoeff nu) m n) JJ := by
        unfold guardedConv
        refine continuousOn_finsetSum _ fun i hi => continuousOn_finsetSum _ fun j hj => ?_
        by_cases h' : i + j = 0
        · simp only [h', true_or, ite_true]; exact continuousOn_const
        · simp only [h', false_or, Bool.true_eq_false, false_and, ite_false]
          rw [mem_range] at hi hj
          exact continuousOn_const.mul (ih _ (by omega) _ _ rfl)
      refine ((continuousOn_const (c := -((15 : ℚ) : ℂ))).mul hg |>.div hQ.continuousOn
        fun nu hn => QC_ne hn h).congr fun nu hn => ?_
      show eigenCoeff nu m n = -((15 : ℚ) : ℂ) * guardedConv true waveCoeff (eigenCoeff nu) m n
        / symbol nu (exponent (muRoot nu) m n)
      rw [eq_div_iff (QC_ne hn h), mul_comm]
      exact eigenCoeff_rec h (QC_ne hn h)

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
