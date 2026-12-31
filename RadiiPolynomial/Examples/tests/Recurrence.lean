import RadiiPolynomial.Analysis.SequenceSpace.Recurrence
import Mathlib.Algebra.Polynomial.Basis

/-!
# What fails without monotonicity of the recurrence coefficients?

The positive cases and the failures use the same weight conventions.
The falling recurrence gives bounded quotient columns, point readings and a bounded
generator at weight one, yet no pure geometric weight admits its product.
-/

noncomputable section

namespace RadiiPolynomial.Tests.Recurrence

open WeightedBasis RadiiPolynomial.Recurrence

/-- Of these two products at weight one, only powers admit bounded division. -/
theorem unit_division {d : ℝ} (hd : 0 ≤ d) {w : ℕ → ℝ} [PosWeight w] (hw : ∀ n, w n = 1) :
    ∃ B D : Space w →L[ℝ] Space w →L[ℝ] Space w,
      IsProduct (ultraspherical d) B ∧ IsProduct (fun _ => 0) D ∧
      (∀ K : ℝ, 0 ≤ K → ¬ HasBoundedDivision B K) ∧
      (∀ K : ℝ, 0 ≤ K → (HasBoundedDivision D K ↔ 1 ≤ K)) := by
  have eq (n : ℕ) : w n = (1 : ℝ)^n := by rw [hw, one_pow]
  obtain ⟨B, hB, _, _⟩ := geometric_product _ (ultraspherical_zero d)
    (ultraspherical_monotone hd) (ultraspherical_le_half hd) le_rfl eq
  obtain ⟨D, hD, _, _⟩ := geometric_product (fun _ => 0) rfl monotone_const (fun _ => by norm_num) le_rfl eq
  refine ⟨B, D, hB, hD, ?_, ?_⟩
  · intro K hk
    rw [hB.ultraspherical_division_iff hd le_rfl eq hk]
    norm_num
  · intro K hk
    simpa using hD.taylor_division_iff le_rfl eq hk

/-- The basis constructor agrees with ordinary polynomial multiplication. -/
theorem powers {w : ℕ → ℝ} [PosWeight w]
    (hw : Monotone w) (hm : ∀ i k, w (i+k) ≤ w i * w k) :
    let j := coordinates (Polynomial.basisMonomials ℝ) w
    ∃! B : Space w →L[ℝ] Space w →L[ℝ] Space w, ‖B‖ ≤ 1 ∧
      ∀ x y, B (j x) (j y) = j (x*y) := by
  apply existsUnique_extension (c := fun _ => 0) (Polynomial.basisMonomials ℝ)
    _ _ rfl monotone_const (fun _ => by norm_num) hw hm
  · simp
  · intro n
    simp [Polynomial.monomial_mul_monomial, Nat.add_comm]

/-- Without a monotonicity hypothesis, power multiplication with bound one is
equivalent to submultiplicativity of the weight. -/
theorem power_weight_iff {w : ℕ → ℝ} [PosWeight w] :
    let j := coordinates (Polynomial.basisMonomials ℝ) w
    (∃! B : Space w →L[ℝ] Space w →L[ℝ] Space w, ‖B‖ ≤ 1 ∧
      ∀ x y, B (j x) (j y) = j (x*y)) ↔ ∀ i k, w (i+k) ≤ w i * w k := by
  let a := Polynomial.basisMonomials ℝ
  have step (i k : ℕ) : a i * a k = a (i+k) := by
    simp [a, Polynomial.monomial_mul_monomial]
  change (∃! B : Space w →L[ℝ] Space w →L[ℝ] Space w, ‖B‖ ≤ 1 ∧
    ∀ x y, B (coordinates a w x) (coordinates a w y) = coordinates a w (x*y)) ↔ _
  rw [product_iff w a zero_le_one]
  simp only [step, coordinates_basis, norm_atom, one_mul]

/-- The same family of powers reads the ordinary polynomial at any admitted point. -/
theorem power_evaluation_iff {w : ℕ → ℝ} [PosWeight w] (t : ℝ) :
    (∃! F : Space w →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧
      ∀ p, F (coordinates (Polynomial.basisMonomials ℝ) w p) = p.eval t) ↔
      ∀ n : ℕ, |t^n| ≤ w n := by
  simpa [Polynomial.eval_monomial] using
    extend_iff (Polynomial.basisMonomials ℝ) w (Polynomial.leval t) zero_le_one

/-- No existing multiplication is needed to construct the real Legendre
product at unit weight. Bonnet's recurrence identifies it with Gaunt's. -/
theorem real_legendre :
    ∃ B : Space (unitWeight (M := ℕ)) →L[ℝ] Space (unitWeight (M := ℕ)) →L[ℝ]
        Space (unitWeight (M := ℕ)),
      IsProduct (ultraspherical 1) B ∧ ‖B‖ ≤ 1 ∧
      ∀ x y : Legendre.Series ℝ unitWeight, B x.toCarrier y.toCarrier = (x * y).toCarrier := by
  obtain ⟨B, hB, _, hb⟩ := geometric_product (w := unitWeight) _ (ultraspherical_zero 1)
    (ultraspherical_monotone (by norm_num)) (ultraspherical_le_half (by norm_num))
    (ν := 1) le_rfl (fun _ => by simp [unitWeight])
  exact ⟨B, hB, hb, hB.legendre_mul⟩

/-- The two-sided unit and associativity come from finite multiplication. -/
theorem power_algebra {w : ℕ → ℝ} [PosWeight w] (hm : ∀ i k, w (i+k) ≤ w i * w k) :
    let j := coordinates (Polynomial.basisMonomials ℝ) w
    ∃ B : Space w →L[ℝ] Space w →L[ℝ] Space w, ‖B‖ ≤ 1 ∧
      (∀ x y, B (j x) (j y) = j (x*y)) ∧
      (∀ x, B (atom w 0) x = x) ∧ (∀ x, B x (atom w 0) = x) ∧
      ∀ x y z, B (B x y) z = B x (B y z) := by
  obtain ⟨B, ⟨hb, h⟩, _⟩ := power_weight_iff.mpr hm
  have hunit := coordinates_basis (Polynomial.basisMonomials ℝ) w 0
  simp only [Polynomial.coe_basisMonomials, Polynomial.monomial_zero_left] at hunit
  refine ⟨B, hb, h, ?_⟩
  rw [← hunit]
  exact product_laws w (Polynomial.basisMonomials ℝ) h

section Positive

/-- A falling backward coefficient after degree one. This violates monotonicity. -/
def falling (n : ℕ) : ℝ := if n = 0 then 0 else 1 / ((n : ℝ)+1)

theorem falling_zero : falling 0 = 0 := by simp [falling]

theorem falling_nonneg (n : ℕ) : 0 ≤ falling n := by
  unfold falling
  split <;> positivity

theorem falling_le_half (n : ℕ) : falling n ≤ 1/2 := by
  cases n with
  | zero => rw [falling_zero]; norm_num
  | succ j =>
    simp only [falling, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])

variable {w : ℕ → ℝ} [PosWeight w] (hw : ∀ n, w n = 1)
include hw

omit [PosWeight w] in
theorem cost_at_unit (n : ℕ) : divisionCost falling w n ≤ 2 * w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [divisionCost_zero, hw]; norm_num
    | 1 => norm_num [divisionCost, falling, hw]
    | 2 => norm_num [divisionCost, falling, hw]
    | 3 => norm_num [divisionCost, falling, hw]
    | j+4 =>
      have hi := ih (j+2) (by omega)
      rw [hw, mul_one] at hi
      rw [divisionCost_succ falling (j+3), show j+3-1 = j+2 by omega, hw, hw, mul_one]
      apply (div_le_iff₀ (show 0 < 1-falling (j+3) by linarith [falling_le_half (j+3)])).mpr
      have h : falling (j+3) ≤ 1/4 := by
        rw [falling, ite_eq_right (by omega), Nat.cast_add, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith [mul_le_mul_of_nonneg_left hi (falling_nonneg (j+3))]

/-- Division at unit weight costs at most two. -/
theorem division_at_unit :
    ∃ Q : Space w →L[ℝ] Space w, Q (atom w 0) = 0 ∧
      (∀ n, Q ((1-falling n) • atom w (n+1) + falling n • atom w (n-1)) = atom w n) ∧
      ‖Q‖ ≤ 2 :=
  (exists_division_iff falling falling_nonneg (fun n => by linarith [falling_le_half n]) 2
    (by norm_num)).mpr (cost_at_unit hw)

/-- The coordinate itself acts contractively. -/
theorem coordinate_at_unit :
    ∃ J : Space w →L[ℝ] Space w, ‖J‖ ≤ 1 ∧ ∀ n, J (atom w n) = generatorColumn falling w n := by
  have h : ∀ n, ‖generatorColumn falling w n‖ ≤ 1 * w n := by
    intro n
    have bound := norm_generatorColumn_le (w := w) falling falling_nonneg
      (by intro i j _; rw [hw i, hw j]) (fun i j => by simp [hw])
      (fun i => by linarith [falling_le_half i]) n
    rwa [hw 1] at bound
  exact ⟨ofColumns h, norm_ofColumns_le h zero_le_one, ofColumns_atom h⟩

/-- Each point reading is contractive, even though no bounded product exists. -/
theorem read_at_unit (t : ℝ) (ht : |t| ≤ 1) :
    ∃ F : Space w →L[ℝ] ℝ, ‖F‖ ≤ 1 ∧ F (atom w 0) = 1 ∧ F (atom w 1) = t ∧
      ∀ n, F (atom w n) = mode falling t n := by
  have h : ∀ n, ‖mode falling t n‖ ≤ 1 * w n := by
    intro n
    rw [Real.norm_eq_abs, hw, one_mul]
    exact abs_mode_le_one falling t falling_zero falling_le_half ht n
  refine ⟨ofColumns h, norm_ofColumns_le h zero_le_one, ?_, ?_, ofColumns_atom h⟩
  · rw [ofColumns_atom, mode]
  · rw [ofColumns_atom, mode]

end Positive

variable {w : ℕ → ℝ} [PosWeight w]
    {B : Space w →L[ℝ] Space w →L[ℝ] Space w}

/-- The diagonal leading coefficient grows linearly in the degree. -/
theorem leading_falling (hb : IsProduct falling B) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    lpOneAlg.toRealSeq (B (atom w m) (atom w n)) (m+n) = (m:ℝ) * n / (m+n : ℝ) := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    have h := hb.leading_coefficient falling_zero (fun i => by linarith [falling_le_half i]) m n
    have en : falling n = 1 / ((n : ℝ)+1) := by simp [falling, hn.ne']
    have lo : 0 < (n : ℝ) := by exact_mod_cast hn
    by_cases h0 : m = 0
    · subst m
      rw [falling_zero, en, hb.unit, show atom w (n+1) = lpOneAlg.single (n+1) (1 : ℝ) from rfl,
        lpOneAlg.toRealSeq_single,
        ite_eq_left (Nat.zero_add _), sub_zero, one_mul, mul_one] at h
      change lpOneAlg.toRealSeq (B (atom w 1) (atom w n)) (1+n) = _
      rw [h]
      push_cast
      field_simp
      ring
    have em : falling m = 1 / ((m:ℝ)+1) := by simp [falling, h0]
    have lm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [ih (n+1) (by omega) (by omega)] at h
    apply mul_left_cancel₀ (show 1 - falling m ≠ 0 by linarith [falling_le_half m])
    rw [h, em, en]
    push_cast
    field_simp
    ring

/-- The obstruction persists for every geometric weight, however large the radius. -/
theorem no_product {ν : ℝ} (hw : ∀ n, w n = ν^n) :
    ¬ ∃ B : Space w →L[ℝ] Space w →L[ℝ] Space w, IsProduct falling B := by
  rintro ⟨B, hB⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2*‖B‖)
  have h : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have hp : 0 < m := by exact_mod_cast h
  have hc := (le_abs_self _).trans (leading_coefficient_le_norm hw B m m)
  rw [leading_falling hB m m hp hp, show (m:ℝ)*m/(m+m:ℝ) = m/2 by field_simp; ring] at hc
  linarith

end RadiiPolynomial.Tests.Recurrence
