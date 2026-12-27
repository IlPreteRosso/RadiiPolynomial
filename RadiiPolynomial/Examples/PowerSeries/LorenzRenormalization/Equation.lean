import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.BlockReturn
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Certificate
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Substitution

/-!
# A renormalization operator for Lorenz maps: the equation and its secant operator

The state is a pair of absolutely summable sequences. `val x e` is the value of the expression `e`
at the state `x`, and `D x y e` is its secant operator: `val_sub` states
`val x e - val y e = D x y e (x - y)`. In the case of a substitution both the argument and the
series change; the change of the argument is priced by `sec`. `G` is the pair of equations
multiplied by `λ`, `T` is its secant operator (`G_sub`), and `mem_rem` encloses the columns of
`T`. No derivative is used.
-/

noncomputable section

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

open RadiiPolynomial

/-! ### The state space and its two components -/

/-- The weight one on both components. -/
abbrev W : Fin 2 × ℕ → ℝ := unitWeight

/-- Pairs of absolutely summable sequences, with the sum of the two norms. -/
abbrev Y := lpOneAlg (Fin 2 × ℕ) (WeightedScalar ℝ W)

theorem weight_Y (m : Fin 2 × ℕ) :
    FiberTrivialization.weight (E := WeightedScalar ℝ W) m = 1 := by
  rw [WeightedScalar.fiberTrivialization_weight]

/-- The component `i` of a state. -/
def pr (i : Fin 2) : Y →L[ℝ] A :=
  lpOneAlg.liftCLM (fun m => if m.1 = i then Xg ^ m.2 else 0) 1 (fun m => by
    rw [weight_Y, mul_one]
    split
    · rw [Xg_pow, lpOneAlg.norm_single, weight_one, norm_one, one_mul]
    · simp)

/-- A sequence placed in the component `i`. -/
def inj (i : Fin 2) : A →L[ℝ] Y :=
  lpOneAlg.liftCLM (fun k => lpOneAlg.single (i, k) 1) 1 (fun k => by
    rw [weight_one, mul_one, lpOneAlg.norm_single, weight_Y, norm_one, one_mul])

theorem pr_single (i : Fin 2) (m : Fin 2 × ℕ) :
    pr i (lpOneAlg.single m 1) = if m.1 = i then Xg ^ m.2 else 0 := by
  rw [pr, lpOneAlg.liftCLM_single, one_smul]

theorem inj_pow (i : Fin 2) (k : ℕ) : inj i (Xg ^ k) = lpOneAlg.single (i, k) 1 := by
  rw [inj, Xg_pow, lpOneAlg.liftCLM_single, one_smul]

theorem norm_pr_le (i : Fin 2) (x : Y) : ‖pr i x‖ ≤ ‖x‖ :=
  (lpOneAlg.norm_liftCLM_apply_le _ 1 _ x).trans_eq (one_mul _)

theorem norm_inj_le (i : Fin 2) (u : A) : ‖inj i u‖ ≤ ‖u‖ :=
  (lpOneAlg.norm_liftCLM_apply_le _ 1 _ u).trans_eq (one_mul _)

theorem pr_inj (i j : Fin 2) (u : A) : pr i (inj j u) = if j = i then u else 0 := by
  have h : (pr i).comp (inj j) = if j = i then ContinuousLinearMap.id ℝ A else 0 :=
    clm_ext fun k => by
      rw [ContinuousLinearMap.comp_apply, inj_pow, pr_single]
      split <;> simp
  have h2 := congr($h u)
  rw [ContinuousLinearMap.comp_apply] at h2
  rw [h2]
  split <;> simp

/-! ### Expressions -/

/-- Value of an expression at a state. -/
def val (x : Y) : E → A
  | .con q => (q : ℝ) • 1
  | .X => Xg
  | .add a b => val x a + val x b
  | .smul q a => (q : ℝ) • val x a
  | .mul a b => val x a * val x b
  | .sq a => val x a * val x a
  | .app i a => comp (val x a) (pr i x)

/-- The secant operator of an expression between two states. -/
def D (x y : Y) : E → Y →L[ℝ] A
  | .con _ => 0
  | .X => 0
  | .add a b => D x y a + D x y b
  | .smul q a => (q : ℝ) • D x y a
  | .mul a b => (lpOneAlg.mulRightCLM (val x b)).comp (D x y a) +
      (lpOneAlg.mulLeftCLM (val y a)).comp (D x y b)
  | .sq a => (lpOneAlg.mulRightCLM (val x a + val y a)).comp (D x y a)
  | .app i a => (comp (val x a)).comp (pr i) +
      (lpOneAlg.mulLeftCLM (sec (val x a) (val y a) (pr i y))).comp (D x y a)

section Sound

variable {c : Fin 2 → List ℚ} {r : ℚ}

/-- Both components of `x` are within `r` of the polynomials `c i`. -/
def Near (c : Fin 2 → List ℚ) (r : ℚ) (x : Y) : Prop := ∀ i, Mem Xg ⟨c i, r⟩ (pr i x)

theorem pr_split (c : Fin 2 → List ℚ) (x : Y) (i : Fin 2) :
    pr i x = ev Xg (c i) + (pr i x - ev Xg (c i)) := by abel

theorem mag_cast_lt {U : Ball} (h : mag U < 1) : (mag U : ℝ) < 1 := by exact_mod_cast h

theorem mem_encl {x : Y} (hx : Near c r x) (e : E) (he : ok c r e = true) :
    Mem Xg (encl c r e) (val x e) := by
  induction e with
  | con q => exact Mem.con q
  | X => exact Mem.gen
  | add a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    exact (iha he.1).add (ihb he.2)
  | smul q a ih => exact (ih he).smul q
  | mul a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    exact (iha he.1).mul norm_Xg (ihb he.2)
  | sq a ih => exact (ih he).mul norm_Xg (ih he)
  | app i a ih =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at he
    have h1 := ih he.1
    have h2 := h1.norm_le norm_Xg
    have h3 := mag_cast_lt he.2
    rw [val, pr_split c x i, map_add]
    exact (mem_horner h3 h2 h2 h1 h1 (c i)).1.add
      (Mem.of_norm ((norm_comp_le (h2.trans h3.le) _).trans (hx i)))

theorem val_sub {x y : Y} (hx : Near c r x) (hy : Near c r y) (e : E) (he : ok c r e = true) :
    val x e - val y e = D x y e (x - y) := by
  induction e with
  | con q => simp [val, D]
  | X => simp [val, D]
  | add a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    simp only [val, D, _root_.add_apply]
    rw [← iha he.1, ← ihb he.2]; abel
  | smul q a ih =>
    simp only [val, D, _root_.smul_apply]
    rw [← ih he, smul_sub]
  | mul a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    simp only [val, D, _root_.add_apply, ContinuousLinearMap.comp_apply, lpOneAlg.mulRightCLM_apply,
      lpOneAlg.mulLeftCLM_apply]
    rw [← iha he.1, ← ihb he.2]; ring
  | sq a ih =>
    simp only [val, D, ContinuousLinearMap.comp_apply, lpOneAlg.mulRightCLM_apply]
    rw [← ih he]; ring
  | app i a ih =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at he
    have h1 := (mem_encl hx a he.1).norm_le norm_Xg
    have h2 := (mem_encl hy a he.1).norm_le norm_Xg
    simp only [val, D, _root_.add_apply, ContinuousLinearMap.comp_apply, lpOneAlg.mulLeftCLM_apply]
    rw [← ih he.1, ← comp_sub_comp (mag_cast_lt he.2) h1 h2, map_sub, map_sub]
    abel

theorem mem_dencl {x y h : Y} (hx : Near c r x) (hy : Near c r y) {col : Fin 2 → Ball → Ball}
    (hcol : ∀ i U u, Mem Xg U u → (mag U : ℝ) < 1 → Mem Xg (col i U) (comp u (pr i h)))
    (e : E) (he : ok c r e = true) : Mem Xg (dencl c r col e) (D x y e h) := by
  induction e with
  | con q => exact Mem.zero
  | X => exact Mem.zero
  | add a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    exact (iha he.1).add (ihb he.2)
  | smul q a ih => exact (ih he).smul q
  | mul a b iha ihb =>
    simp only [ok, Bool.and_eq_true] at he
    exact ((iha he.1).mul norm_Xg (mem_encl hx b he.2)).add
      ((mem_encl hy a he.1).mul norm_Xg (ihb he.2))
  | sq a ih =>
    refine (ih he).mul norm_Xg ?_
    have h1 := (mem_encl hx a he).add (mem_encl hy a he)
    simp only [Mem, badd, bsmul, ev_padd, ev_psmul, Rat.cast_add, Rat.cast_mul] at h1 ⊢
    norm_num at h1 ⊢
    rw [two_smul, two_mul]
    exact h1
  | app i a ih =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at he
    have h1 := mem_encl hx a he.1
    have h2 := mem_encl hy a he.1
    have h3 := mag_cast_lt he.2
    refine (hcol i _ _ h1 h3).add (Mem.mul norm_Xg ?_ (ih he.1))
    rw [pr_split c y i, map_add]
    refine (mem_horner h3 (h1.norm_le norm_Xg) (h2.norm_le norm_Xg) h1 h2 (c i)).2.add
      (Mem.of_norm ((norm_sec_le h3 (h1.norm_le norm_Xg) (h2.norm_le norm_Xg) _).trans ?_))
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, div_eq_mul_one_div (r : ℝ), mul_comm (r : ℝ)]
    exact mul_le_mul_of_nonneg_left (hy i) (one_div_nonneg.mpr (sub_nonneg.mpr h3.le))

/-! ### The equation and its columns -/

/-- Identity on the first component, twice the backward shift on the second. -/
def sh (i : Fin 2) : A →L[ℝ] A := if i = 0 then ContinuousLinearMap.id ℝ A else (2 : ℝ) • shift

theorem mem_sh (i : Fin 2) {C : Ball} {u : A} (h : Mem Xg C u) : Mem Xg (shB i C) (sh i u) := by
  unfold shB sh
  split
  · exact h
  · simpa using (mem_shift h).smul 2

/-- Component `i` of the equation: `λ x_i - R_i`. -/
def res (x : Y) (i : Fin 2) : A := val x eL * pr i x - sh i (val x (eR i))

/-- The two equations, multiplied by `λ`. -/
def G (x : Y) : Y := ∑ i, inj i (res x i)

/-- Component `i` of the secant operator of `G`. -/
def TC (x y : Y) (i : Fin 2) : Y →L[ℝ] A :=
  (lpOneAlg.mulRightCLM (pr i x)).comp (D x y eL) + (lpOneAlg.mulLeftCLM (val y eL)).comp (pr i) -
    (sh i).comp (D x y (eR i))

/-- The secant operator of `G`. -/
def T (x y : Y) : Y →L[ℝ] Y := ∑ i, (inj i).comp (TC x y i)

theorem okAll_iff {r : ℚ} (h : okAll r = true) :
    ok cen r eL = true ∧ ∀ i, ok cen r (eR i) = true := by
  simp only [okAll, Bool.and_eq_true] at h
  refine ⟨h.1.1, fun i => ?_⟩
  unfold eR
  split
  exacts [h.1.2, h.2]

theorem G_sub {r : ℚ} (h : okAll r = true) {x y : Y} (hx : Near cen r x) (hy : Near cen r y) :
    G x - G y = T x y (x - y) := by
  obtain ⟨hL, hR⟩ := okAll_iff h
  simp only [G, T, _root_.sum_apply, ← Finset.sum_sub_distrib, ContinuousLinearMap.comp_apply,
    ← map_sub]
  refine Finset.sum_congr rfl fun i _ => congrArg (inj i) ?_
  simp only [TC, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    lpOneAlg.mulRightCLM_apply, lpOneAlg.mulLeftCLM_apply]
  rw [← val_sub hx hy eL hL, ← val_sub hx hy (eR i) (hR i), res, res, map_sub, map_sub]
  ring

theorem mem_res {r : ℚ} (h : okAll r = true) {x : Y} (hx : Near cen r x) (i : Fin 2) :
    Mem Xg (resB cen r i) (res x i) := by
  obtain ⟨hL, hR⟩ := okAll_iff h
  have h1 := ((mem_encl hx eL hL).mul norm_Xg (hx i)).add
    ((mem_sh i (mem_encl hx (eR i) (hR i))).smul (-1))
  simpa [res, sub_eq_add_neg, resB] using h1

/-- The remainder of a column after its diagonal part. -/
theorem mem_rem {r : ℚ} (h : okAll r = true) {x y : Y} (hx : Near cen r x) (hy : Near cen r y)
    {i₀ : Fin 2} {k : ℕ} {col : Fin 2 → Ball → Ball}
    (hcol : ∀ i U u, Mem Xg U u → (mag U : ℝ) < 1 →
      Mem Xg (col i U) (comp u (pr i (lpOneAlg.single (i₀, k) 1)))) (i : Fin 2) :
    Mem Xg (remB cen r lam0 i₀ col i) (TC x y i (lpOneAlg.single (i₀, k) 1) -
      (lam0 : ℝ) • pr i (lpOneAlg.single (i₀, k) 1)) := by
  obtain ⟨hL, hR⟩ := okAll_iff h
  have h1 := (mem_dencl hx hy hcol eL hL).mul norm_Xg (hx i)
  have h2 := (mem_sh i (mem_dencl hx hy hcol (eR i) (hR i))).smul (-1)
  have h3 : Mem Xg ⟨[], if i = i₀ then mag (badd (encl cen r eL) ⟨[-lam0], 0⟩) else 0⟩
      (val y eL * pr i (lpOneAlg.single (i₀, k) 1) -
        (lam0 : ℝ) • pr i (lpOneAlg.single (i₀, k) 1)) := by
    refine Mem.of_norm ?_
    rw [pr_single]
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      have h4 := ((mem_encl hy eL hL).add (Mem.con (X := Xg) (-lam0))).norm_le norm_Xg
      have h5 : val y eL * Xg ^ k - (lam0 : ℝ) • Xg ^ k =
          (val y eL + ((-lam0 : ℚ) : ℝ) • 1) * Xg ^ k := by
        rw [add_mul, smul_mul_assoc, one_mul, Rat.cast_neg, neg_smul, sub_eq_add_neg]
      rw [h5]
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h4)
      rw [Xg_pow, lpOneAlg.norm_single, weight_one, norm_one, one_mul]
    · simp [hi, Ne.symm hi]
  have h6 := (h1.add h3).add h2
  refine (congrArg (Mem Xg _) ?_).mp h6
  simp only [TC, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    lpOneAlg.mulRightCLM_apply, lpOneAlg.mulLeftCLM_apply, Rat.cast_neg, Rat.cast_one, neg_smul,
    one_smul]
  abel

theorem col_fin (i₀ : Fin 2) (k : ℕ) (i : Fin 2) (U : Ball) (u : A) (hu : Mem Xg U u)
    (h1 : (mag U : ℝ) < 1) :
    Mem Xg (colFin i₀ k i U) (comp u (pr i (lpOneAlg.single (i₀, k) 1))) := by
  rw [pr_single]
  by_cases hi : i = i₀
  · simp only [colFin, hi, ite_true]
    rw [comp_pow ((hu.norm_le norm_Xg).trans h1.le)]
    exact hu.pow norm_Xg k
  · simp only [colFin, hi, Ne.symm hi, ite_false, map_zero]
    exact Mem.zero

theorem col_inf (i₀ : Fin 2) {m k : ℕ} (hk : m ≤ k) (i : Fin 2) (U : Ball) (u : A)
    (hu : Mem Xg U u) (h1 : (mag U : ℝ) < 1) :
    Mem Xg (colInf i₀ m i U) (comp u (pr i (lpOneAlg.single (i₀, k) 1))) := by
  rw [pr_single]
  have h2 := hu.norm_le norm_Xg
  by_cases hi : i = i₀
  · simp only [colInf, hi, ite_true]
    rw [comp_pow (h2.trans h1.le)]
    refine Mem.of_norm ((norm_pow_le u k).trans ?_)
    rw [Rat.cast_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 k).trans
      (pow_le_pow_of_le_one ((norm_nonneg _).trans h2) h1.le hk)
  · simp only [colInf, hi, Ne.symm hi, ite_false, map_zero]
    exact Mem.zero

end Sound

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
