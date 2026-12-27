import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.EvenExtension
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Shooting
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Statement

/-!
# An even solitary wave of the Kawahara equation: the end theorem

The three recursions are written as sums over antidiagonals of `ℕ × ℕ`, and `expSum_equation` turns
each into a differential equation on `x > -1`: for the wave, for the solution used for the kernel,
and for the eigenfunction. Real parts give real functions, and the even extension gives functions on
the line. `kawahara_even_soliton` puts the pieces together.
-/

open Finset ComplexConjugate Filter Topology

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

open ComplexBall

/-! ### The recursions as identities on `ℕ × ℕ` -/

/-- Convolution on `ℕ × ℕ`. -/
private noncomputable def pairConv (f g : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1), f i j * g (m - i) (n - j)

private theorem guardedConv_true (g : ℕ → ℕ → ℂ) (m n : ℕ) :
    guardedConv true waveCoeff g m n = pairConv waveCoeff g m n := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [waveCoeff_zero]
  · rw [ite_eq_right (by simpa using h)]

private theorem guardedConv_false (m n : ℕ) :
    guardedConv false waveCoeff waveCoeff m n = pairConv waveCoeff waveCoeff m n := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases h : i + j = 0 ∨ i + j = m + n
  · rw [ite_eq_left (by simpa using h)]
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp [waveCoeff_zero]
    · rw [show m - i = 0 by omega, show n - j = 0 by omega, waveCoeff_zero, mul_zero]
  · rw [ite_eq_right (by simpa using h)]

private theorem family_conv (g : ℕ → ℕ → ℂ) (s : ℂ) (p : ℕ × ℕ) :
    ∑ q ∈ antidiagonal p, family false waveCoeff s q.1 * family false g s q.2
      = pairConv waveCoeff g p.1 p.2 * (s ^ p.1 * conj s ^ p.2) := by
  obtain ⟨m, n⟩ := p
  rw [sum_anti (fun q => family false waveCoeff s q.1 * family false g s q.2), pairConv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have h1 : s ^ m = s ^ i * s ^ (m - i) := by rw [← pow_add]; congr 1; omega
  have h2 : conj s ^ n = conj s ^ j * conj s ^ (n - j) := by rw [← pow_add]; congr 1; omega
  simp only [family, Bool.false_eq_true, ite_false, h1, h2]
  ring

private theorem exponents_add (mu : ℂ) (p q : ℕ × ℕ) :
    exponents mu (p + q) = exponents 0 p + exponents mu q := by
  simp only [exponents, exponent, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The recursion of the wave, as a sum over the antidiagonal. -/
private theorem rec_a (s : ℂ) (p : ℕ × ℕ) : symbol 0 (exponents 0 p) * family false waveCoeff s p
    = -(15 / 2) * ∑ q ∈ antidiagonal p,
        family false waveCoeff s q.1 * family false waveCoeff s q.2 := by
  rw [family_conv]
  obtain ⟨m, n⟩ := p
  have key : symbol 0 (exponent 0 m n) * waveCoeff m n
      = -(15 / 2) * pairConv waveCoeff waveCoeff m n := by
    rcases Nat.lt_trichotomy (m + n) 1 with h | h | h
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      simp [pairConv, waveCoeff_zero]
    · have h0 : symbol 0 (exponent 0 m n) = 0 := by
        have h1 := symbol_muRoot (nu := 0) le_rfl
        have h2 : symbol 0 lamRoot = 0 := h1
        rcases (by omega : (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [exponent] using h2
        · have h3 := symbol_conj lamRoot
          rw [h2, map_zero] at h3
          simpa [exponent] using h3
      have h4 : pairConv waveCoeff waveCoeff m n = 0 := by
        rcases (by omega : (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [pairConv, sum_range_succ, waveCoeff_zero]
      rw [h0, h4]; ring
    · have := waveCoeff_rec h (QA_ne h)
      rw [guardedConv_false] at this
      push_cast at this
      exact this
  simp only [family, exponents, Bool.false_eq_true, ite_false]
  linear_combination (s ^ m * conj s ^ n) * key

/-- The family weighted by `m` solves the linearized recursion. -/
private theorem rec_t (s : ℂ) (p : ℕ × ℕ) : symbol 0 (exponents 0 p) * family true waveCoeff s p
    = -15 * ∑ q ∈ antidiagonal p, family false waveCoeff s q.1 * family true waveCoeff s q.2 := by
  have e : ∀ q, family true waveCoeff s q = (q.1 : ℂ) * family false waveCoeff s q := fun q => by
    simp [family]; ring
  have h1 : ∑ q ∈ antidiagonal p, family false waveCoeff s q.1 * family true waveCoeff s q.2
      = ∑ q ∈ antidiagonal p, family true waveCoeff s q.1 * family false waveCoeff s q.2 := by
    refine sum_equiv (Equiv.prodComm _ _) (fun q => ?_) fun q _ => ?_
    · rw [HasAntidiagonal.mem_antidiagonal, HasAntidiagonal.mem_antidiagonal, add_comm]
      rfl
    · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm]
  have h2 : (p.1 : ℂ) * ∑ q ∈ antidiagonal p,
        family false waveCoeff s q.1 * family false waveCoeff s q.2
      = ∑ q ∈ antidiagonal p, family true waveCoeff s q.1 * family false waveCoeff s q.2
        + ∑ q ∈ antidiagonal p, family false waveCoeff s q.1 * family true waveCoeff s q.2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [← HasAntidiagonal.mem_antidiagonal.1 hq, e, e, Prod.fst_add]
    push_cast
    ring
  rw [← h1] at h2
  rw [e]
  linear_combination (p.1 : ℂ) * rec_a s p - (15 / 2 : ℂ) * h2

/-- The recursion of the eigenfunction, as a sum over the antidiagonal. -/
private theorem rec_c {nu : ℝ} (hn : nu ∈ JJ) (s : ℂ) (p : ℕ × ℕ) :
    symbol nu (exponents (muRoot nu) p) * family false (eigenCoeff nu) s p
      = -15 * ∑ q ∈ antidiagonal p,
          family false waveCoeff s q.1 * family false (eigenCoeff nu) s q.2 := by
  rw [family_conv]
  obtain ⟨m, n⟩ := p
  have key : symbol nu (exponent (muRoot nu) m n) * eigenCoeff nu m n
      = -15 * pairConv waveCoeff (eigenCoeff nu) m n := by
    by_cases h : m + n = 0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      have : exponent (muRoot nu) 0 0 = muRoot nu := by simp [exponent]
      rw [this, symbol_muRoot (JJ_le hn).2]
      simp [pairConv, waveCoeff_zero]
    · have := eigenCoeff_rec h (QC_ne hn h)
      rw [guardedConv_true] at this
      push_cast at this
      exact this
  simp only [family, exponents, Bool.false_eq_true, ite_false]
  linear_combination (s ^ m * conj s ^ n) * key

private theorem pos_a (wt : Bool) (s : ℂ) (p : ℕ × ℕ) :
    family wt waveCoeff s p = 0 ∨ 0 < (exponents 0 p).re := by
  obtain ⟨m, n⟩ := p
  by_cases h : m + n = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    left; simp [family, waveCoeff_zero]
  · right
    have h1 : (0 : ℝ) < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero h
    have h2 := lam_re_ge
    rw [exponents, exponent_re, Complex.zero_re, zero_add]
    exact mul_pos h1 (by linarith)

private theorem re_chain {h z : ℕ × ℕ → ℂ} (hG : Admissible h z) (r : ℂ) :
    DerivChain fun k x => (r * expSum h z k x).re :=
  fun k _ hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_expSum hG k hx).const_mul r)

private theorem re_lim {h z : ℕ × ℕ → ℂ} (hG : Admissible h z)
    (hp : ∀ p, h p = 0 ∨ 0 < (z p).re) (r : ℂ) (k : ℕ) :
    Tendsto (fun x => (r * expSum h z k x).re) atTop (𝓝 0) := by
  have h1 := (Complex.continuous_re.tendsto _).comp ((tendsto_expSum hG hp k).const_mul r)
  rw [mul_zero, Complex.zero_re] at h1
  exact h1

/-! ### The end theorem -/

/-- **An even solitary wave of the Kawahara equation.** At `T = 0.35`, `c = 0.9` there is an even
nonzero `C^4` function `u` on the line which solves `L u + lam3 u^2 = 0` and tends to 0 at both ends
with its derivatives of order at most 3. Every element `w` of the kernel of the linearization,
`DF u w = 0`, that is of class `C^4` and tends to 0 at both ends with its derivatives through order
3 is a real multiple of `u'`. There are a real `nu` within `1/1000` of `-1.145218` and an even
nonzero `C^4` function `v` that tends to 0 at both ends with `DF u v = nu v`.

Not proved: a distance from `u` to an approximation, uniqueness of `u` or an identification with the
wave of the reference, simplicity of `nu`, a further eigenvalue, the periodic problem, and stability
in time. -/
theorem kawahara_even_soliton : ∃ u : ℝ → ℝ,
    ContDiff ℝ 4 u ∧ Function.Even u ∧ u ≠ 0 ∧
    (∀ k : ℕ, k ≤ 3 → TendsToZero (iteratedDeriv k u)) ∧
    (∀ x : ℝ, L u x + (lam3 : ℝ) * u x ^ 2 = 0) ∧
    (∀ w : ℝ → ℝ, ContDiff ℝ 4 w →
      (∀ k : ℕ, k ≤ 3 → TendsToZero (iteratedDeriv k w)) →
      (∀ x : ℝ, DF u w x = 0) →
      ∃ a : ℝ, ∀ x : ℝ, w x = a * deriv u x) ∧
    (∃ (nu : ℝ) (v : ℝ → ℝ), |nu - (nuCentre : ℝ)| ≤ (nuTol : ℝ) ∧
      ContDiff ℝ 4 v ∧ Function.Even v ∧ v ≠ 0 ∧ TendsToZero v ∧
      ∀ x : ℝ, DF u v x = nu * v x) := by
  have L1 : (lam1 : ℚ) = l1 := by norm_num [lam1, aT, T, c, l1]
  have L2 : (lam2 : ℚ) = l2 := by norm_num [lam2, bT, T, c, l2]
  have L3 : (lam3 : ℚ) = 15 / 2 := by norm_num [lam3, c]
  obtain ⟨s, hs, hS, o1, o3, o2, t0, t13⟩ := exists_manifoldParameter
  -- the wave on the half line
  have gA := admissible_family false maj_a hs norm_zero_le (by simp)
  have gB := admissible_family true maj_a hs norm_zero_le (by simp)
  set U : ℕ → ℝ → ℝ := fun k x =>
    (1 * expSum (family false waveCoeff s) (exponents 0) k x).re with hUdef
  have hU : DerivChain U := re_chain gA 1
  have lU : ∀ k, Tendsto (U k) atTop (𝓝 0) := re_lim gA (pos_a false s) 1
  have hUc : ∀ k x, expSum (family false waveCoeff s) (exponents 0) k x = (U k x : ℂ) := by
    intro k x
    simp only [hUdef, one_mul]
    exact (Complex.conj_eq_iff_re.1 (expSum_conj s k x)).symm
  have oU : ∀ x, -1 < x → U 0 x - l1 * U 2 x + l2 * U 4 x + 15 / 2 * (U 0 x * U 0 x) = 0 := by
    intro x hx
    have h := expSum_equation gA gA (exponents_add 0) (rec_a s) hx
    simp only [hUc, Complex.ofReal_zero, sub_zero, one_mul] at h
    refine Complex.ofReal_injective ?_
    push_cast
    linear_combination h
  have u1 : U 1 0 = 0 := by simp [hUdef, valueAtZero_eq_expSum, o1]
  have u3 : U 3 0 = 0 := by simp [hUdef, valueAtZero_eq_expSum, o3]
  have u2 : U 2 0 ≠ 0 := by
    intro h
    have h1 := hUc 2 0
    rw [h, valueAtZero_eq_expSum, Complex.ofReal_zero] at h1
    exact o2 (by simpa using h1)
  -- a decaying solution of the linearized equation
  set P : ℕ → ℝ → ℂ := expSum (family true waveCoeff s) (exponents 0) with hP
  have oP : ∀ x, 0 ≤ x → P 0 x - l1 * P 2 x + l2 * P 4 x + 15 * (U 0 x * P 0 x) = 0 := by
    intro x hx
    have h := expSum_equation gB gA (exponents_add 0) (rec_t s) (x := x) (by linarith)
    simpa only [hUc, Complex.ofReal_zero, sub_zero, one_mul] using h
  have p0 : P 0 0 ≠ 0 := by rw [hP, valueAtZero_eq_expSum]; simpa using t0
  have p13 : (P 1 0 * conj (P 3 0)).im ≠ 0 := by
    have e : P 1 0 * conj (P 3 0)
        = valueAtZero true waveCoeff 0 1 s * conj (valueAtZero true waveCoeff 0 3 s) := by
      rw [hP, valueAtZero_eq_expSum, valueAtZero_eq_expSum, map_mul, map_pow, map_neg, map_one]
      ring
    rw [e]; exact t13.ne'
  have it := evenExt_iter hU u1 u3
  have ev : Function.Even (evenExt U 0) := evenExt_even
  refine ⟨evenExt U 0, evenExt_contDiff hU u1 u3, ev, ?_, fun k hk => ?_, fun x => ?_, ?_, ?_⟩
  · intro h
    have d1 : ∀ x, evenExt U 1 x = 0 := fun x => by
      have h1 := evenExt_deriv hU u1 u3 (k := 0) (by norm_num) x
      rw [h] at h1
      exact h1.unique (hasDerivAt_const x 0)
    have h2 := evenExt_deriv hU u1 u3 (k := 1) (by norm_num) 0
    rw [show evenExt U 1 = fun _ => 0 from funext d1] at h2
    have h3 := h2.unique (hasDerivAt_const 0 0)
    rw [evenExt_of_nonneg _ le_rfl] at h3
    exact u2 h3
  · rw [it k (by omega)]; exact evenExt_lim (lU k)
  · have h := oU |x| (by linarith [abs_nonneg x])
    rw [L, it 2 (by norm_num), it 4 (by norm_num), evenExt_abs (by decide), evenExt_abs (by decide),
      evenExt_abs (by decide), L1, L2, L3]
    push_cast
    linear_combination h
  · intro w hw lw ow
    have hW : ∀ k ≤ 3, ∀ x, HasDerivAt (iteratedDeriv k w) (iteratedDeriv (k + 1) w x) x := by
      intro k hk x
      rw [iteratedDeriv_succ]
      exact (hw.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < 4)) x).hasDerivAt
    have oW : ∀ x, iteratedDeriv 0 w x - l1 * iteratedDeriv 2 w x + l2 * iteratedDeriv 4 w x
        + 15 * (evenExt U 0 x * iteratedDeriv 0 w x) = 0 := by
      intro x
      have h := ow x
      rw [DF, L, L1, L2, L3] at h
      push_cast at h
      rw [iteratedDeriv_zero]
      linear_combination h
    obtain ⟨a, ha⟩ := kernel hU oU lU u1 u3 u2 (P := P)
      (fun k _ x hx => hasDerivAt_expSum gB k (by linarith)) oP
      (fun k _ => tendsto_expSum gB (pos_a true s) k) p0 p13
      (fun x hx => evenExt_of_nonneg 0 hx) ev hW oW (fun k hk => (lw k hk).1)
      (fun k hk => (lw k hk).2)
    refine ⟨a, fun x => ?_⟩
    rw [(evenExt_deriv hU u1 u3 (k := 0) (by norm_num) x).deriv]
    rcases le_or_gt 0 x with h | h
    · have := (ha x h).1
      rwa [iteratedDeriv_zero, ← evenExt_of_nonneg (f := U) 1 h] at this
    · have := (ha (-x) (by linarith)).2
      rw [iteratedDeriv_zero, neg_neg] at this
      rw [evenExt_of_neg _ h, this]; ring
  · -- the eigenfunction
    obtain ⟨nu, hn, d13, d01⟩ := exists_eigenparameter hs hS
    have mre := mu_re_ge hn
    have gC := admissible_family false (eigenCoeff_maj hn) hs (mu_norm_le hn) (by linarith)
    have pC : ∀ p, family false (eigenCoeff nu) s p = 0 ∨ 0 < (exponents (muRoot nu) p).re := by
      intro p
      right
      rw [exponents, exponent_re]
      have := lam_re_ge
      positivity
    set r : ℂ := Complex.I * conj (valueAtZero false (eigenCoeff nu) (muRoot nu) 1 s) with hr
    set Q : ℕ → ℝ → ℂ := expSum (family false (eigenCoeff nu) s) (exponents (muRoot nu)) with hQ
    set G : ℕ → ℝ → ℝ := fun k x => (r * Q k x).re with hGdef
    have hG : DerivChain G := re_chain gC r
    have lG : ∀ k, Tendsto (G k) atTop (𝓝 0) := re_lim gC pC r
    have G0 : ∀ k, G k 0 = (-1) ^ k * (valueAtZero false (eigenCoeff nu) (muRoot nu) 1 s
        * conj (valueAtZero false (eigenCoeff nu) (muRoot nu) k s)).im := by
      intro k
      simp only [hGdef, hQ, valueAtZero_eq_expSum, hr]
      have : ((-1 : ℂ)) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
      rw [this, mul_left_comm, Complex.re_ofReal_mul]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have g1 : G 1 0 = 0 := by rw [G0, Complex.mul_conj, Complex.ofReal_im, mul_zero]
    have g3 : G 3 0 = 0 := by rw [G0, d13, mul_zero]
    have oG : ∀ x, -1 < x →
        (1 - nu) * G 0 x - l1 * G 2 x + l2 * G 4 x + 15 * (U 0 x * G 0 x) = 0 := by
      intro x hx
      have h := expSum_equation gC gA (exponents_add (muRoot nu)) (rec_c hn s) hx
      rw [hUc] at h
      have h2 := congrArg (fun q => (r * q).re) h
      simp only [mul_zero, Complex.zero_re] at h2
      rw [← h2]
      have e : ∀ (a b c : ℂ) (nu l l' u : ℝ), r * ((1 - nu) * a - l * b + l' * c + 15 * (u * a))
          = ((1 - nu : ℝ) : ℂ) * (r * a) - (l : ℂ) * (r * b) + (l' : ℂ) * (r * c)
            + ((15 * u : ℝ) : ℂ) * (r * a) := by
        intros; push_cast; ring
      have e1 := e (Q 0 x) (Q 2 x) (Q 4 x) nu l1 l2 (U 0 x)
      push_cast at e1 ⊢
      rw [e1]
      have c1 : ∀ (t : ℝ) (q : ℂ), ((t : ℂ) * q).re = t * q.re := Complex.re_ofReal_mul
      have q1 : ((l1 : ℚ) : ℂ) = ((l1 : ℝ) : ℂ) := by push_cast; rfl
      have q2 : ((l2 : ℚ) : ℂ) = ((l2 : ℝ) : ℂ) := by push_cast; rfl
      rw [q1, q2, show (1 : ℂ) - nu = ((1 - nu : ℝ) : ℂ) by push_cast; rfl,
        show (15 : ℂ) * (U 0 x : ℂ) = ((15 * U 0 x : ℝ) : ℂ) by push_cast; rfl,
        Complex.add_re, Complex.add_re, Complex.sub_re, c1, c1, c1, c1]
      simp only [hGdef]
      ring
    have it' := evenExt_iter hG g1 g3
    refine ⟨nu, evenExt G 0, ?_, evenExt_contDiff hG g1 g3, evenExt_even, ?_, evenExt_lim (lG 0),
      fun x => ?_⟩
    · have h1 := hn.1
      have h2 := hn.2
      norm_num [nuL, nuH] at h1 h2
      rw [abs_le]
      norm_num [nuCentre, nuTol]
      constructor <;> linarith
    · intro h
      have h1 := congrFun h 0
      rw [evenExt_of_nonneg _ le_rfl, G0, Pi.zero_apply, pow_zero, one_mul] at h1
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1 d01
      linarith
    · have h := oG |x| (by linarith [abs_nonneg x])
      rw [DF, L, it' 2 (by norm_num), it' 4 (by norm_num), evenExt_abs (by decide),
        evenExt_abs (by decide), evenExt_abs (by decide), evenExt_abs (by decide), L1, L2, L3]
      push_cast
      linear_combination h

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
