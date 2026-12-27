import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Substitution
import RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Arithmetic

/-!
# A renormalization operator for Lorenz maps: substitution

Soundness of the ball arithmetic in a commutative Banach algebra (`Mem`), and the substitution of
one power series into another in the Taylor algebra `A` of weight one. `comp u F` is `F ∘ u`, the
value of `F` at `u` by `l1Weighted.aeval_of_norm_le`. `sec u v F` is the divided difference
`F[u, v]`, the value at one of `l1Weighted.secant`. The laws of `sec` are read off the library's
operator: the change of the value, the norm bound, the value on the constants and the product with
the generator. `mem_horner` encloses `comp` and `sec` of a polynomial by one Horner recursion.
-/

noncomputable section

namespace RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization

open RadiiPolynomial

/-! ### Balls in a commutative Banach algebra with a generator of norm at most one -/

section Algebra

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] (X : B)

/-- The polynomial with coefficient list `p` at `X`, in Horner form. -/
def ev : List ℚ → B
  | [] => 0
  | c :: p => (c : ℝ) • 1 + X * ev p

theorem ev_padd (p q : List ℚ) : ev X (padd p q) = ev X p + ev X q := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons b q =>
      simp only [padd, ev, ih, Rat.cast_add, add_smul, mul_add]
      abel

theorem ev_psmul (c : ℚ) (p : List ℚ) : ev X (psmul c p) = (c : ℝ) • ev X p := by
  induction p with
  | nil => simp [psmul, ev]
  | cons a p ih =>
    simp only [psmul, List.map_cons, ev] at ih ⊢
    rw [ih, smul_add, smul_smul, Rat.cast_mul, mul_smul_comm]

theorem ev_pmul (p q : List ℚ) : ev X (pmul p q) = ev X p * ev X q := by
  induction p with
  | nil => simp [pmul, ev]
  | cons a p ih =>
    simp only [pmul, ev, ev_padd, ev_psmul, ih, Rat.cast_zero, zero_smul, zero_add, add_mul,
      smul_mul_assoc, one_mul, mul_assoc]

variable [NormOneClass B]

theorem norm_ev_le {X : B} (hX : ‖X‖ ≤ 1) (p : List ℚ) : ‖ev X p‖ ≤ (l1 p : ℝ) := by
  induction p with
  | nil => simp [ev, l1]
  | cons a p ih =>
    refine (norm_add_le _ _).trans ?_
    rw [l1, Rat.cast_add, Rat.cast_abs]
    refine add_le_add (by rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]) ?_
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans ih)

/-- `u` lies in the ball about the polynomial `C.p` with radius `C.e`. -/
def Mem (C : Ball) (u : B) : Prop := ‖u - ev X C.p‖ ≤ (C.e : ℝ)

variable {X}

theorem Mem.norm_le (hX : ‖X‖ ≤ 1) {C : Ball} {u : B} (h : Mem X C u) : ‖u‖ ≤ (mag C : ℝ) := by
  have h1 := norm_ev_le hX C.p
  have h2 := norm_le_insert' u (ev X C.p)
  rw [mag, Rat.cast_add]
  exact h2.trans (add_le_add h1 h)

omit [NormOneClass B] in
theorem Mem.zero : Mem X ⟨[], 0⟩ (0 : B) := by simp [Mem, ev]

omit [NormOneClass B] in
theorem Mem.con (q : ℚ) : Mem X ⟨[q], 0⟩ ((q : ℝ) • (1 : B)) := by simp [Mem, ev]

omit [NormOneClass B] in
theorem Mem.gen : Mem X ⟨[0, 1], 0⟩ X := by simp [Mem, ev]

omit [NormOneClass B] in
theorem Mem.of_norm {e : ℚ} {u : B} (h : ‖u‖ ≤ (e : ℝ)) : Mem X ⟨[], e⟩ u := by
  simpa [Mem, ev] using h

omit [NormOneClass B] in
theorem Mem.add {C D : Ball} {u v : B} (hu : Mem X C u) (hv : Mem X D v) :
    Mem X (badd C D) (u + v) := by
  simp only [Mem, badd, ev_padd, Rat.cast_add] at *
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

omit [NormOneClass B] in
theorem Mem.smul (c : ℚ) {C : Ball} {u : B} (hu : Mem X C u) :
    Mem X (bsmul c C) ((c : ℝ) • u) := by
  simp only [Mem, bsmul, ev_psmul, Rat.cast_mul, Rat.cast_abs] at *
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

theorem Mem.clean (hX : ‖X‖ ≤ 1) {C : Ball} {u : B} (hu : Mem X C u) : Mem X (clean C) u := by
  set q := (C.p.take deg).map rnd with hq
  have h1 := norm_ev_le hX (padd C.p (psmul (-1) q))
  rw [ev_padd, ev_psmul, Rat.cast_neg, Rat.cast_one, neg_one_smul, ← sub_eq_add_neg] at h1
  have h2 : ((C.e + l1 (padd C.p (psmul (-1) q)) : ℚ) : ℝ) ≤
      ((LorenzRenormalization.clean C).e : ℝ) :=
    Rat.cast_le.mpr (le_max_left _ _)
  refine le_trans ?_ h2
  rw [Rat.cast_add]
  exact (norm_sub_le_norm_sub_add_norm_sub u (ev X C.p) _).trans (add_le_add hu h1)

theorem Mem.mul (hX : ‖X‖ ≤ 1) {C D : Ball} {u v : B} (hu : Mem X C u) (hv : Mem X D v) :
    Mem X (bmul C D) (u * v) := by
  refine Mem.clean hX ?_
  simp only [Mem, ev_pmul, Rat.cast_add, Rat.cast_mul]
  have h : u * v - ev X C.p * ev X D.p = u * (v - ev X D.p) + (u - ev X C.p) * ev X D.p := by ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans ?_))
  · exact mul_le_mul (hu.norm_le hX) hv (norm_nonneg _) ((norm_nonneg _).trans (hu.norm_le hX))
  · exact mul_le_mul hu (norm_ev_le hX _) (norm_nonneg _) ((norm_nonneg _).trans hu)

theorem Mem.pow (hX : ‖X‖ ≤ 1) {C : Ball} {u : B} (hu : Mem X C u) (k : ℕ) :
    Mem X (bpow C k) (u ^ k) := by
  induction k with
  | zero => simpa [bpow] using Mem.con (X := X) 1
  | succ k ih => rw [pow_succ']; exact hu.mul hX ih

omit [NormOneClass B] in
/-- Splitting a polynomial after `K` coefficients. -/
theorem ev_split (p : List ℚ) (K : ℕ) :
    ev X p = ∑ k ∈ Finset.range K, ((p.getD k 0 : ℚ) : ℝ) • X ^ k + X ^ K * ev X (p.drop K) := by
  induction K generalizing p with
  | zero => simp
  | succ K ih =>
    cases p with
    | nil => simp [ev]
    | cons a p =>
      rw [ev, ih p, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, pow_zero, mul_add,
        Finset.mul_sum, mul_smul_comm, ← pow_succ', ← mul_assoc]
      abel

end Algebra

/-! ### Substitution in the unit-weight Taylor algebra -/

/-- The weight one. -/
def one' : PosReal := ⟨1, one_pos⟩

theorem coe_one' : (one' : ℝ) = 1 := rfl

/-- Absolutely summable coefficient sequences with the Cauchy product. -/
abbrev A := l1Weighted one'

/-- The generator. -/
def Xg : A := lpOneAlg.single 1 1

theorem weight_one (n : ℕ) : FiberTrivialization.weight (E := ScaledReal one') n = 1 := by
  rw [WeightedScalar.fiberTrivialization_weight, coe_one', one_pow]

theorem Xg_pow (k : ℕ) : Xg ^ k = lpOneAlg.single k 1 := lpOneAlg.gen_pow_eq_single one' k

theorem norm_Xg : ‖Xg‖ ≤ 1 := by
  rw [Xg, lpOneAlg.norm_single, weight_one, norm_one, one_mul]

/-- `F ↦ F ∘ u`. -/
def comp (u : A) : A →L[ℝ] A :=
  if h : ‖u‖ ≤ 1 then (l1Weighted.aeval_of_norm_le one' u h).toContinuousLinearMap else 0

variable {u v : A}

theorem comp_eq (h : ‖u‖ ≤ 1) (F : A) : comp u F = l1Weighted.aeval_of_norm_le one' u h F := by
  rw [comp, dite_eq_left h]; rfl

theorem comp_one (h : ‖u‖ ≤ 1) : comp u 1 = 1 := by rw [comp_eq h, map_one]

theorem comp_X (h : ‖u‖ ≤ 1) : comp u Xg = u := by
  rw [comp_eq h]; exact l1Weighted.aeval_of_norm_le_gen one' u h

theorem comp_mul (h : ‖u‖ ≤ 1) (F G : A) : comp u (F * G) = comp u F * comp u G := by
  rw [comp_eq h, comp_eq h, comp_eq h, map_mul]

theorem comp_pow (h : ‖u‖ ≤ 1) (k : ℕ) : comp u (Xg ^ k) = u ^ k := by
  rw [comp_eq h, map_pow, ← comp_eq h, comp_X h]

theorem norm_comp_le (h : ‖u‖ ≤ 1) (F : A) : ‖comp u F‖ ≤ ‖F‖ := by
  rw [comp_eq h]; exact lpOneAlg.norm_geomAeval_of_norm_le_apply_le ℝ one' u h F

/-- Two bounded linear maps on `A` agree if they agree on the powers of the generator. -/
theorem clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S T : A →L[ℝ] F}
    (h : ∀ k, S (Xg ^ k) = T (Xg ^ k)) : S = T :=
  lpOneAlg.continuousLinearMap_ext fun k => by rw [← Xg_pow]; exact h k

/-- `F ↦ F[u, v]`: the ordered secant `l1Weighted.secant` at the direction one, and `0` outside its
domain. -/
def sec (u v : A) : A →L[ℝ] A :=
  if h : ‖u‖ ≤ 1 ∧ ‖v‖ < 1 then (l1Weighted.secant (ν := one') h.1 h.2).flip 1 else 0

section Sec

variable {ρ : ℝ} (hρ : ρ < 1) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ)
include hρ hu hv

theorem sec_eq (F : A) :
    sec u v F = l1Weighted.secant (ν := one') (hu.trans hρ.le) (hv.trans_lt hρ) F 1 := by
  rw [sec, dite_eq_left ⟨hu.trans hρ.le, hv.trans_lt hρ⟩]; rfl

theorem norm_sec_le (F : A) : ‖sec u v F‖ ≤ 1 / (1 - ρ) * ‖F‖ := by
  rw [sec_eq hρ hu hv, one_div_mul_eq_div]
  exact (ContinuousLinearMap.unit_le_opNorm _ 1 norm_one.le).trans
    (l1Weighted.norm_secant_le (ν := one') _ hv hρ F)

/-- `F ∘ u - F ∘ v = F[u, v] (u - v)`. -/
theorem comp_sub_comp (F : A) : comp u F - comp v F = sec u v F * (u - v) := by
  rw [comp_eq (hu.trans hρ.le), comp_eq (hv.trans hρ.le), sec_eq hρ hu hv]
  exact (l1Weighted.aeval_sub_eq_secant (ν := one') _ _ F).trans
    (l1Weighted.secant_apply_eq_mul _ _ (Commute.all _ _) F)

theorem sec_one : sec u v 1 = 0 := by
  rw [sec_eq hρ hu hv, ← pow_zero Xg, Xg_pow, l1Weighted.secant_single, powSecant_zero,
    _root_.zero_apply]

theorem sec_X_mul (F : A) : sec u v (Xg * F) = comp u F + v * sec u v F := by
  rw [sec_eq hρ hu hv, sec_eq hρ hu hv, comp_eq (hu.trans hρ.le), mul_comm v]
  exact (l1Weighted.secant_gen_mul (ν := one') _ _ F 1).trans (by rw [mul_one])

theorem mem_horner {U : Ball} (h1 : Mem Xg U u) (h2 : Mem Xg U v) (l : List ℚ) :
    Mem Xg (horner l U).1 (comp u (ev Xg l)) ∧ Mem Xg (horner l U).2 (sec u v (ev Xg l)) := by
  induction l with
  | nil => simpa [horner, ev] using Mem.zero (X := Xg)
  | cons c l ih =>
    have hu1 := hu.trans hρ.le
    constructor
    · rw [ev, map_add, map_smul, comp_one hu1, comp_mul hu1, comp_X hu1]
      exact (Mem.con c).add (h1.mul norm_Xg ih.1)
    · rw [ev, map_add, map_smul, sec_one hρ hu hv, smul_zero, zero_add, sec_X_mul hρ hu hv]
      exact ih.1.add (h2.mul norm_Xg ih.2)

end Sec

/-- Backward shift, the bounded left inverse of multiplication by the generator. -/
def shift : A →L[ℝ] A :=
  lpOneAlg.liftCLM (fun k => match k with | 0 => 0 | k + 1 => Xg ^ k) 1 (fun k => by
    rw [weight_one, mul_one]
    cases k with
    | zero => simp
    | succ k =>
      show ‖Xg ^ k‖ ≤ 1
      rw [Xg_pow, lpOneAlg.norm_single, weight_one, norm_one, one_mul])

theorem shift_pow_succ (k : ℕ) : shift (Xg ^ (k + 1)) = Xg ^ k := by
  rw [shift, Xg_pow, lpOneAlg.liftCLM_single, one_smul]

theorem shift_one : shift 1 = 0 := by
  rw [← pow_zero Xg, shift, Xg_pow, lpOneAlg.liftCLM_single, one_smul]

theorem shift_X_mul (F : A) : shift (Xg * F) = F := by
  have h : shift.comp (lpOneAlg.mulLeftCLM Xg) = ContinuousLinearMap.id ℝ A := clm_ext fun k => by
    rw [ContinuousLinearMap.comp_apply, lpOneAlg.mulLeftCLM_apply, ← pow_succ', shift_pow_succ,
      ContinuousLinearMap.id_apply]
  simpa using congr($h F)

theorem norm_shift_le (F : A) : ‖shift F‖ ≤ ‖F‖ := by
  rw [shift]; exact (lpOneAlg.norm_liftCLM_apply_le _ 1 _ F).trans_eq (one_mul _)

theorem mem_shift {C : Ball} {F : A} (h : Mem Xg C F) : Mem Xg ⟨C.p.tail, C.e⟩ (shift F) := by
  have h1 : ev Xg C.p.tail = shift (ev Xg C.p) := by
    cases C.p with
    | nil => simp [ev]
    | cons a p => rw [ev, map_add, map_smul, shift_one, smul_zero, zero_add, shift_X_mul]; rfl
  simp only [Mem] at *
  rw [h1, ← map_sub]
  exact (norm_shift_le _).trans h

/-- `X · shift F = F - F(0)`. -/
theorem X_mul_shift (F : A) : Xg * shift F = F - (l1Weighted.toSeq F 0) • (1 : A) := by
  have h : (lpOneAlg.mulLeftCLM Xg).comp shift = ContinuousLinearMap.id ℝ A -
      (l1Weighted.toSeq_CLM 0).smulRight (1 : A) := clm_ext fun k => by
    rw [ContinuousLinearMap.comp_apply, lpOneAlg.mulLeftCLM_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    have h0 : l1Weighted.toSeq_CLM (ν := one') 0 (Xg ^ k) = if k = 0 then 1 else 0 := by
      rw [Xg_pow]
      show lpOneAlg.toRealSeq (lpOneAlg.single (E := ScaledReal one') k 1) 0 = _
      rw [lpOneAlg.toRealSeq_single]; simp only [eq_comm]
    rw [h0]
    cases k with
    | zero => rw [pow_zero, shift_one]; simp
    | succ k => rw [shift_pow_succ, pow_succ']; simp
  have h2 : Xg * shift F = F - (l1Weighted.toSeq_CLM 0 F) • (1 : A) := by simpa using congr($h F)
  exact h2

/-- Evaluation at a point of the closed unit disk, after a substitution. -/
theorem eval_comp (h : ‖u‖ ≤ 1) {w : ℝ} (hw : |w| ≤ 1) (F : A) :
    l1Weighted.eval (comp u F) w = l1Weighted.eval F (l1Weighted.eval u w) := by
  have hw' : ‖l1Weighted.eval u w‖ ≤ (one' : ℝ) := (l1Weighted.abs_eval_le u hw).trans h
  have hw1 : ‖w‖ ≤ (one' : ℝ) := hw
  have hu : ‖u‖ ≤ (one' : ℝ) := h
  have h1 : (l1Weighted.aeval_of_norm_le one' w hw1).comp (l1Weighted.aeval_of_norm_le one' u hu) =
      l1Weighted.aeval_of_norm_le one' (l1Weighted.eval u w) hw' :=
    l1Weighted.algHom_ext one' (by
      have h2 := l1Weighted.aeval_of_norm_le_gen one' u hu
      have h3 := l1Weighted.aeval_of_norm_le_gen one' (l1Weighted.eval u w) hw'
      rw [ContinuousAlgHom.comp_apply, h2, h3]
      exact l1Weighted.aeval_of_norm_le_apply_real (ν := one') w hw u)
  rw [comp_eq h]
  exact (l1Weighted.aeval_of_norm_le_apply_real (ν := one') w hw _).symm.trans
    ((congr($h1 F)).trans (l1Weighted.aeval_of_norm_le_apply_real (ν := one') _ hw' F))

end RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization
