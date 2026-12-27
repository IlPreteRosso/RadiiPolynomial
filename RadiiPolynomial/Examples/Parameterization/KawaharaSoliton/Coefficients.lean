import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Certificate

/-!
# An even solitary wave of the Kawahara equation: the coefficients and their enclosures

The exponents `m lambda + n conj lambda` of the wave and `mu(nu) + m lambda + n conj lambda` of the
eigenfunction, the two coefficient families `waveCoeff` and `eigenCoeff nu` with their recursions,
and the proof that every coefficient of degree at most 20 lies in its ball of the tables.
-/

open Finset ComplexConjugate

namespace RadiiPolynomial.Examples.Parameterization.KawaharaSoliton

open ComplexBall

/-! ### The exponents -/

/-- The characteristic polynomial `1 - nu - z^2/12 + 239/2880 z^4` of the linear part minus `nu`. -/
noncomputable def symbol (nu : ℝ) (z : ℂ) : ℂ := 1 - nu - (l1 : ℂ) * z ^ 2 + (l2 : ℂ) * z ^ 4

/-- The modulus of `mu^2`, for `nu ≤ 0`. -/
noncomputable def Mr (nu : ℝ) : ℝ := √((1 - nu) / (l2 : ℝ))

/-- For `nu ≤ 0`, the root of `symbol nu` in the open first quadrant (`symbol_muRoot`). -/
noncomputable def muRoot (nu : ℝ) : ℂ := ⟨√((Mr nu + (X0 : ℝ)) / 2), √((Mr nu - (X0 : ℝ)) / 2)⟩

/-- The root `lambda = mu(0)`: the exponents of the wave are `m lambda + n conj lambda`. -/
noncomputable def lamRoot : ℂ := muRoot 0

/-- The exponent `mu + m lambda + n conj lambda`. -/
noncomputable def exponent (mu : ℂ) (m n : ℕ) : ℂ := mu + (m * lamRoot + n * conj lamRoot)

private theorem Mr_ge {nu : ℝ} (h : nu ≤ 0) : 1 ≤ Mr nu := by
  apply Real.le_sqrt_of_sq_le
  norm_num [l2]
  linarith

theorem symbol_muRoot {nu : ℝ} (h : nu ≤ 0) : symbol nu (muRoot nu) = 0 := by
  have hM := Mr_ge h
  have hM2 : Mr nu ^ 2 = (1 - nu) / (l2 : ℝ) := Real.sq_sqrt (by norm_num [l2]; linarith)
  have h1 : √((Mr nu + (X0 : ℝ)) / 2) ^ 2 = (Mr nu + (X0 : ℝ)) / 2 :=
    Real.sq_sqrt (by norm_num [X0]; linarith)
  have h2 : √((Mr nu - (X0 : ℝ)) / 2) ^ 2 = (Mr nu - (X0 : ℝ)) / 2 :=
    Real.sq_sqrt (by norm_num [X0]; linarith)
  unfold muRoot
  set r := √((Mr nu + (X0 : ℝ)) / 2)
  set s := √((Mr nu - (X0 : ℝ)) / 2)
  have e : (⟨r, s⟩ : ℂ) ^ 2 = ⟨(X0 : ℝ), 2 * r * s⟩ := by
    apply Complex.ext
    · simp only [pow_two, Complex.mul_re]; nlinarith
    · simp only [pow_two, Complex.mul_im]; ring
  have e4 : (⟨r, s⟩ : ℂ) ^ 4 = (⟨r, s⟩ ^ 2) ^ 2 := by ring
  have h3 : (r * s) ^ 2 = (Mr nu ^ 2 - (X0 : ℝ) ^ 2) / 4 := by rw [mul_pow, h1, h2]; ring
  rw [hM2] at h3
  unfold symbol
  rw [e4, e]
  apply Complex.ext
  · simp [pow_two, l1, l2, X0] at h3 ⊢
    nlinarith
  · simp [pow_two, l1, l2, X0]
    ring

theorem muRoot_mem {nu : ℝ} {nl nh : ℚ} {k : MuC} (hok : k.ok nl nh = true) (h1 : (nl : ℝ) ≤ nu)
    (h2 : nu ≤ nh) : Mem (muRoot nu) k.ball := by
  simp only [MuC.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hok
  have hl : (0 : ℝ) < (l2 : ℝ) := by norm_num [l2]
  have M1 : (k.Ml : ℝ) ≤ Mr nu := by
    apply Real.le_sqrt_of_sq_le
    have : ((k.Ml : ℝ)) ^ 2 ≤ (1 - nh) / l2 := by exact_mod_cast b1
    exact this.trans (by gcongr)
  have M2 : Mr nu ≤ k.Mh := by
    apply Real.sqrt_le_iff.2 ⟨by exact_mod_cast a2, ?_⟩
    have : (1 - nl) / l2 ≤ ((k.Mh : ℝ)) ^ 2 := by exact_mod_cast b2
    exact le_trans (by gcongr) this
  have r1 : (k.rl : ℝ) ≤ √((Mr nu + (X0 : ℝ)) / 2) := by
    apply Real.le_sqrt_of_sq_le
    have : ((k.rl : ℝ)) ^ 2 ≤ (k.Ml + X0) / 2 := by exact_mod_cast b3
    linarith
  have r2 : √((Mr nu + (X0 : ℝ)) / 2) ≤ k.rh := by
    apply Real.sqrt_le_iff.2 ⟨by exact_mod_cast a4, ?_⟩
    have : ((k.Mh : ℝ) + X0) / 2 ≤ (k.rh : ℝ) ^ 2 := by exact_mod_cast b4
    linarith
  have s1 : (k.sl : ℝ) ≤ √((Mr nu - (X0 : ℝ)) / 2) := by
    apply Real.le_sqrt_of_sq_le
    have : ((k.sl : ℝ)) ^ 2 ≤ (k.Ml - X0) / 2 := by exact_mod_cast b5
    linarith
  have s2 : √((Mr nu - (X0 : ℝ)) / 2) ≤ k.sh := by
    apply Real.sqrt_le_iff.2 ⟨by exact_mod_cast a6, ?_⟩
    have : ((k.Mh : ℝ) - X0) / 2 ≤ (k.sh : ℝ) ^ 2 := by exact_mod_cast b6
    linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, muRoot, ComplexBall.centre, MuC.ball]
  push_cast
  refine add_le_add ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

theorem lam_mem : Mem lamRoot lamB := muRoot_mem (check 0) (by simp) (by simp)

theorem exponent_mem {mu : ℂ} {M : ComplexBall} (h : Mem mu M) (m n : ℕ) :
    Mem (exponent mu m n) (zB M m n) := by
  have h1 := lam_mem.smul m
  have h2 := lam_mem.conj.smul n
  push_cast at h1 h2
  exact h.add (h1.add h2)

theorem symbol_mem {nu : ℝ} {mu : ℂ} {nB M : ComplexBall} (hn : Mem (nu : ℂ) nB) (h : Mem mu M)
    (m n : ℕ) :
    Mem (symbol nu (exponent mu m n)) (QB nB M m n) := by
  have hz := exponent_mem h m n
  have hw := hz.mul hz
  have := ((mem_ofQ 1).add (hn.smul (-1))).add ((hw.smul (-l1)).add ((hw.mul hw).smul l2))
  have e : symbol nu (exponent mu m n) = ((1 : ℚ) : ℂ) + ((-1 : ℚ) : ℂ) * nu +
      (((-l1 : ℚ) : ℂ) * (exponent mu m n * exponent mu m n) + (l2 : ℂ) *
        (exponent mu m n * exponent mu m n * (exponent mu m n * exponent mu m n))) := by
    unfold symbol; push_cast; ring
  rw [e]
  exact this

/-! ### The recursions -/

/-- Guarded convolution on `ℕ × ℕ`. -/
noncomputable def guardedConv (lin : Bool) (f g : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
    if i + j = 0 ∨ (lin = false ∧ i + j = m + n) then 0 else f i j * g (m - i) (n - j)

/-- The coefficients of the wave: `a_(1,0) = a_(0,1) = 1`. -/
noncomputable def waveCoeff : ℕ → ℕ → ℂ
  | m, n => if m + n = 0 then 0 else if m + n = 1 then 1 else
      -(15 / 2) * (symbol 0 (exponent 0 m n))⁻¹ * ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
        if h : (i + j = 0 ∨ i + j = m + n) ∨ ¬ (i ≤ m ∧ j ≤ n) then 0
        else waveCoeff i j * waveCoeff (m - i) (n - j)
termination_by m n => m + n
decreasing_by all_goals omega

/-- The coefficients of the eigenfunction: `c_(0,0) = 1`. -/
noncomputable def eigenCoeff (nu : ℝ) : ℕ → ℕ → ℂ
  | m, n => if m + n = 0 then 1 else
      -15 * (symbol nu (exponent (muRoot nu) m n))⁻¹ * ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
        if h : i + j = 0 ∨ ¬ (i ≤ m ∧ j ≤ n) then 0
        else waveCoeff i j * eigenCoeff nu (m - i) (n - j)
termination_by m n => m + n
decreasing_by omega

theorem waveCoeff_rec {m n : ℕ} (h : 2 ≤ m + n) (hQ : symbol 0 (exponent 0 m n) ≠ 0) :
    symbol 0 (exponent 0 m n) * waveCoeff m n
      = -((15 / 2 : ℚ) : ℂ) * guardedConv false waveCoeff waveCoeff m n := by
  rw [waveCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
  have : ∀ S : ℂ, symbol 0 (exponent 0 m n) * (-(15 / 2) * (symbol 0 (exponent 0 m n))⁻¹ * S)
      = -((15 / 2 : ℚ) : ℂ) * S := fun S => by push_cast; field_simp
  rw [this]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases h' : i + j = 0 ∨ i + j = m + n
  · rw [dite_eq_left (Or.inl h'), ite_eq_left (by simpa using h')]
  · rw [dite_eq_right (by omega), ite_eq_right (by simpa using h')]

theorem eigenCoeff_rec {nu : ℝ} {m n : ℕ} (h : m + n ≠ 0)
    (hQ : symbol nu (exponent (muRoot nu) m n) ≠ 0) :
    symbol nu (exponent (muRoot nu) m n) * eigenCoeff nu m n
      = -((15 : ℚ) : ℂ) * guardedConv true waveCoeff (eigenCoeff nu) m n := by
  rw [eigenCoeff, ite_eq_right h]
  have : ∀ S : ℂ,
      symbol nu (exponent (muRoot nu) m n) * (-15 * (symbol nu (exponent (muRoot nu) m n))⁻¹ * S)
      = -((15 : ℚ) : ℂ) * S := fun S => by push_cast; field_simp
  rw [this]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases h' : i + j = 0
  · rw [dite_eq_left (Or.inl h'), ite_eq_left (Or.inl h')]
  · rw [dite_eq_right (by omega), ite_eq_right (by simpa using h')]

theorem waveCoeff_zero : waveCoeff 0 0 = 0 := by rw [waveCoeff]; simp

theorem waveCoeff_one {m n : ℕ} (h : m + n = 1) : waveCoeff m n = 1 := by rw [waveCoeff]; simp [h]

theorem eigenCoeff_zero (nu : ℝ) : eigenCoeff nu 0 0 = 1 := by rw [eigenCoeff]; simp

/-! ### Enclosure up to degree 20, majorant in every degree -/

private theorem guardedConv_mem {lin : Bool} {f g : ℕ → ℕ → ℂ} {F G : ℕ → ℕ → ComplexBall} {m n : ℕ}
    (hf : ∀ i j, i ≤ m → j ≤ n → ¬ (i + j = 0 ∨ (lin = false ∧ i + j = m + n)) →
      Mem (f i j) (F i j))
    (hg : ∀ i j, i ≤ m → j ≤ n → ¬ (i + j = 0 ∨ (lin = false ∧ i + j = m + n)) →
      Mem (g (m - i) (n - j)) (G (m - i) (n - j))) :
    Mem (guardedConv lin f g m n) (gB lin F G m n) := by
  refine mem_sum fun i hi => mem_sum fun j hj => ?_
  split_ifs with h
  · exact mem_zero
  · exact (hf i j (by omega) (by omega) h).mul (hg i j (by omega) (by omega) h)

private theorem step_mem {k : ℚ} {S Q x : ℂ} {SB PB t : ComplexBall} (hS : Mem S SB) (hP : Mem Q PB)
    (h : Q * x = -(k : ℂ) * S) (hok : stepOk k SB PB t = true) : Mem x t := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 := ((hS.smul k).add ((mem_point t).mul hP)).norm_le
  have h2 : (k : ℂ) * S + t.centre * Q = -(Q * (x - t.centre)) := by rw [mul_sub, h]; ring
  rw [h2, norm_neg, norm_mul] at h1
  have h3 : ((((SB.smul k).add (ComplexBall.mul ⟨t.re, t.im, 0⟩ PB)).mag : ℚ) : ℝ)
      ≤ t.r * PB.low := by
    exact_mod_cast hok.2
  have h4 : (0 : ℝ) < PB.low := by exact_mod_cast hok.1
  have h5 := hP.low_le
  have h6 : (PB.low : ℝ) * ‖x - t.centre‖ ≤ PB.low * t.r := by
    nlinarith [norm_nonneg (x - t.centre)]
  exact le_of_mul_le_mul_left h6 h4

private theorem allDeg_apply {p : ℕ → ℕ → Bool} (h : allDeg p = true) {m n : ℕ}
    (hmn : m + n ≤ truncationDegree) :
    p m n = true := by
  simp only [allDeg, List.all_eq_true, List.mem_range] at h
  simpa [hmn] using h m (by omega) n (by omega)

private theorem mem_of_data {q : ℚ} {t : ComplexBall} (h : t.re = q ∧ t.im = 0 ∧ t.r = 0) :
    Mem (q : ℂ) t := by
  obtain ⟨h1, h2, h3⟩ := h
  have : t = ofQ q := by cases t; simp_all [ofQ]
  rw [this]; exact mem_ofQ q

theorem mem_real_zero : Mem ((0 : ℝ) : ℂ) (ofQ 0) := by simpa using mem_zero

theorem waveCoeff_step {m n : ℕ} (h2 : 2 ≤ m + n) (h : m + n ≤ truncationDegree) :
    stepOk (15 / 2) (gB false TA TA m n) (QB (ofQ 0) (ofQ 0) m n) (TA m n) = true ∧
      (TA m n).mag ≤ majorantConstant * majorantRatio ^ (m + n) := by
  have := allDeg_apply (check 4) h
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
  simpa using this

theorem waveCoeff_mem (d : ℕ) :
    ∀ m n, m + n = d → d ≤ truncationDegree → Mem (waveCoeff m n) (TA m n) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m n hd hN
    subst hd
    have hc := allDeg_apply (check 4) hN
    rcases Nat.lt_trichotomy (m + n) 1 with h | h | h
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      rw [waveCoeff_zero]
      simpa using mem_of_data (q := 0) (by simpa using hc)
    · rw [waveCoeff_one h]
      simpa using mem_of_data (q := 1) (by simpa [h] using hc)
    · have hs := (waveCoeff_step h hN).1
      have hP := symbol_mem mem_real_zero mem_zero m n
      have hne := hP.ne_zero (by
        simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1)
      exact step_mem (guardedConv_mem
        (fun i j _ _ hg => ih (i + j) (by simp at hg; omega) i j rfl (by omega))
        (fun i j _ _ hg => ih (m - i + (n - j)) (by simp at hg; omega) _ _ rfl (by omega)))
        hP (waveCoeff_rec h hne) hs

section Eig

variable {nu : ℝ} {nB M : ComplexBall} {T : ℕ → ℕ → ComplexBall}

theorem eigenCoeff_step (hc : checkC nB M TA T = true) {m n : ℕ} (h1 : m + n ≠ 0)
    (h : m + n ≤ truncationDegree) :
    stepOk 15 (gB true TA T m n) (QB nB M m n) (T m n) = true ∧
      (T m n).mag ≤ majorantConstant * majorantRatio ^ (m + n) := by
  have := allDeg_apply hc h
  rw [ite_eq_right h1] at this
  simpa using this

theorem symbolC_ne (hn : Mem (nu : ℂ) nB) (hM : Mem (muRoot nu) M)
    (hc : checkC nB M TA T = true) {m n : ℕ}
    (h1 : m + n ≠ 0) (h : m + n ≤ truncationDegree) : symbol nu (exponent (muRoot nu) m n) ≠ 0 := by
  have hs := (eigenCoeff_step hc h1 h).1
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact (symbol_mem hn hM m n).ne_zero hs.1

theorem eigenCoeff_mem (hn : Mem (nu : ℂ) nB) (hM : Mem (muRoot nu) M)
    (hc : checkC nB M TA T = true) (d : ℕ) :
    ∀ m n, m + n = d → d ≤ truncationDegree → Mem (eigenCoeff nu m n) (T m n) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m n hd hN
    subst hd
    by_cases h : m + n = 0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      have hc' := allDeg_apply hc hN
      rw [eigenCoeff_zero]
      simpa using mem_of_data (q := 1) (by simpa using hc')
    · exact step_mem (guardedConv_mem (fun i j _ _ hg => waveCoeff_mem (i + j) i j rfl (by omega))
        (fun i j _ _ hg => ih (m - i + (n - j)) (by simp at hg; omega) _ _ rfl (by omega)))
        (symbol_mem hn hM m n) (eigenCoeff_rec h (symbolC_ne hn hM hc h hN))
        (eigenCoeff_step hc h hN).1

end Eig

/-- The interval for `nu`. -/
def JJ : Set ℝ := Set.Icc (nuL : ℝ) (nuH : ℝ)

theorem nu_mem_wide {nu : ℝ} (h : nu ∈ JJ) : Mem (nu : ℂ) nuBWide := by
  have h1 := h.1
  have h2 := h.2
  have : (nu : ℂ) - nuBWide.centre = ((nu - ((nuL + nuH) / 2 : ℚ) : ℝ) : ℂ) :=
    Complex.ext (by simp [ComplexBall.centre, nuBWide]) (by simp [ComplexBall.centre, nuBWide])
  unfold Mem
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [nuBWide]
  push_cast
  constructor <;> linarith

theorem mu_mem_wide {nu : ℝ} (h : nu ∈ JJ) : Mem (muRoot nu) muWide.ball :=
  muRoot_mem (check 3) h.1 h.2

theorem eigenCoeff_mem_wide {nu : ℝ} (h : nu ∈ JJ) {m n : ℕ} (hN : m + n ≤ truncationDegree) :
    Mem (eigenCoeff nu m n) (TW m n) :=
  eigenCoeff_mem (nu_mem_wide h) (mu_mem_wide h) (check 7) _ m n rfl hN

end RadiiPolynomial.Examples.Parameterization.KawaharaSoliton
