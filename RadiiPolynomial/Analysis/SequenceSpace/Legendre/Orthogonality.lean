import RadiiPolynomial.Algebra.Polynomial.Legendre.Basic
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Orthogonality of the normalized Legendre recurrence

Rodrigues' formula supplies the integral on the shifted interval. The leading
coefficient and the endpoint value identify the unshifted polynomial with the
Bonnet recurrence used by the finite product and the evaluator.
-/

namespace RadiiPolynomial.Legendre
noncomputable section
open Polynomial Function
open scoped BigOperators Interval

/-- Every degree-marked polynomial family over a field gives actual finite coordinates. -/
private def markedBasis {K : Type*} [Field K] (s : Polynomial.Sequence K) :
    Module.Basis ℕ K K[X] :=
  s.basis fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (s.ne_zero i))

@[simp] private theorem markedBasis_apply {K : Type*} [Field K]
    (s : Polynomial.Sequence K) (i : ℕ) : markedBasis s i = s i :=
  s.basis_eq_self _ i

/-- Extract the coefficient of the degree-zero marked basis vector. -/
private def constantCoord {K : Type*} [Field K] (s : Polynomial.Sequence K) :
    K[X] →ₗ[K] K := (markedBasis s).coord 0

@[simp] private theorem constantCoord_apply {K : Type*} [Field K]
    (s : Polynomial.Sequence K) (i : ℕ) :
    constantCoord s (s i) = if i = 0 then 1 else 0 := by
  rw [← markedBasis_apply s i]
  exact (markedBasis s).repr_self_apply i 0

open Nat

private def shifted (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

private def shiftedSeq : Polynomial.Sequence ℝ where
  elems' := shifted
  degree_eq' n := by
    rw [shifted, degree_map_eq_of_injective Int.cast_injective, degree_shiftedLegendre]

private theorem shifted_zero : shifted 0 = 1 := by
  simp [shifted, shiftedLegendre]

private def F (n : ℕ) : ℝ[X] := X ^ n * (1 - X) ^ n

private theorem rodrigues (n : ℕ) :
    (n ! : ℝ) • shifted n = derivative^[n] (F n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast] at h
  rw [← iterate_derivative_map] at h
  simpa [F, shifted, smul_eq_C_mul, C_eq_natCast] using h

private theorem boundary (n j : ℕ) (h : j < n) :
    (derivative^[j] (F n)).eval 0 = 0 ∧ (derivative^[j] (F n)).eval 1 = 0 := by
  have h0 : (X : ℝ[X]) ^ n ∣ F n := dvd_mul_right _ _
  have h1 : (1 - X : ℝ[X]) ^ n ∣ F n := dvd_mul_left _ _
  obtain ⟨p, hp⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j h0
  obtain ⟨q, hq⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j h1
  have hk : n - j ≠ 0 := by omega
  exact ⟨by simp [hp, hk], by simp [hq, hk]⟩

private def integral01 : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (0 : ℝ)..1, p.eval x
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _)
  map_smul' a p := by simp [eval_smul, intervalIntegral.integral_const_mul]

private theorem integral01_derivative_mul (p q : ℝ[X]) :
    integral01 (p * derivative q) =
      p.eval 1 * q.eval 1 - p.eval 0 * q.eval 0 - integral01 (derivative p * q) := by
  simp only [integral01, LinearMap.coe_mk, AddHom.coe_mk, eval_mul]
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x => p.eval x) (v := fun x => q.eval x)
    (u' := fun x => (derivative p).eval x) (v' := fun x => (derivative q).eval x)
    (fun x _ => p.hasDerivAt x) (fun x _ => q.hasDerivAt x)
    ((derivative p).continuous.intervalIntegrable _ _)
    ((derivative q).continuous.intervalIntegrable _ _)

private theorem integral01_iterate (p g : ℝ[X]) (n : ℕ)
    (hb : ∀ j < n, (derivative^[j] g).eval 0 = 0 ∧ (derivative^[j] g).eval 1 = 0) :
    integral01 (p * derivative^[n] g) = (-1 : ℝ) ^ n * integral01 (derivative^[n] p * g) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', integral01_derivative_mul]
    obtain ⟨h0, h1⟩ := hb n (Nat.lt_succ_self _)
    rw [h0, h1, mul_zero, mul_zero, sub_self, zero_sub,
      ih _ (fun j hj => hb j (Nat.lt_succ_of_lt hj)),
      ← Function.iterate_succ_apply, pow_succ]
    ring

private theorem integral01_F_general (a b : ℕ) :
    integral01 (X ^ a * (1 - X) ^ b) =
       (a ! : ℝ) * (b ! : ℝ) / (((a + b + 1) !) : ℝ) := by
  induction a generalizing b with
  | zero =>
    have hp : derivative (-( ((b : ℝ) + 1)⁻¹ • (1 - X : ℝ[X]) ^ (b + 1))) =
        (1 - X : ℝ[X]) ^ b := by
      rw [derivative_neg, derivative_smul, derivative_pow]
      simp only [Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X, zero_sub,
        mul_neg, smul_neg, neg_neg]
      rw [mul_one, ← smul_eq_C_mul, smul_smul]
      simp [Nat.cast_add, Nat.cast_one, show (b : ℝ) + 1 ≠ 0 by positivity]
    have e := integral01_derivative_mul 1
      (-( ((b : ℝ) + 1)⁻¹ • (1 - X : ℝ[X]) ^ (b + 1)))
    rw [hp] at e
    simpa [eval_smul, div_eq_mul_inv, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, mul_inv_rev, show (b ! : ℝ) ≠ 0 by positivity] using e
  | succ a ih =>
    let q : ℝ[X] := (1 - X) ^ (b + 1)
    let p : ℝ[X] := X ^ (a + 1)
    have hp : derivative p = ((a : ℝ) + 1) • X ^ a := by
      change derivative (X ^ (a + 1) : ℝ[X]) = _
      rw [derivative_pow, Nat.add_sub_cancel, derivative_X, mul_one, smul_eq_C_mul]
      simp only [Nat.cast_add, Nat.cast_one]
    have hq : derivative q = (-((b : ℝ) + 1)) • (1 - X) ^ b := by
      change derivative ((1 - X : ℝ[X]) ^ (b + 1)) = _
      rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X, zero_sub,
        mul_neg, mul_one, smul_eq_C_mul, map_neg, neg_mul]
      simp only [Nat.cast_add, Nat.cast_one]
    have e := integral01_derivative_mul p q
    rw [hp, hq, mul_smul_comm, smul_mul_assoc, map_smul, map_smul] at e
    have he : ((b : ℝ) + 1) * integral01 (p * (1 - X) ^ b) =
        ((a : ℝ) + 1) * integral01 (X ^ a * (1 - X) ^ (b + 1)) := by
      simp [p, q, smul_eq_mul] at e
      dsimp [p]
      linear_combination -e
    rw [ih] at he
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
    change integral01 (p * (1 - X) ^ b) = _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hD : ((a + (b + 1) + 1)! : ℝ) ≠ 0 := by positivity
    have hB : (b : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ b, Nat.cast_mul, Nat.cast_succ] at he
    apply (mul_left_cancel₀ hB)
    rw [he]
    ring

private theorem shifted_derivative_at_degree (n : ℕ) :
    derivative^[n] (shifted n) =
      C (((-1 : ℝ) ^ n * ((n + n).choose n : ℝ)) * (n ! : ℝ)) := by
  ext k
  rw [coeff_C, coeff_iterate_derivative, shifted, coeff_map, coeff_shiftedLegendre]
  by_cases hk : k = 0
  · subst k
    simp [Nat.descFactorial_self, nsmul_eq_mul]
    ring
  · have hh : n < k + n := by omega
    simp [hk, Nat.choose_eq_zero_of_lt hh]

/-- Rodrigues and integration by parts give the return directly on the shifted family. -/
private theorem shiftedLegendre_orthogonality (m n : ℕ) :
    integral01 (shifted m * shifted n) =
      if m = n then ((2 : ℝ) * n + 1)⁻¹ else 0 := by
  suffices lower : ∀ m n : ℕ, m ≤ n → integral01 (shifted m * shifted n) =
      if m = n then ((2 : ℝ) * n + 1)⁻¹ else 0 by
    by_cases h : m ≤ n
    · exact lower m n h
    · rw [mul_comm, lower n m (by omega)]
      simp [show n ≠ m by omega, show m ≠ n by omega]
  intro m n h
  have factor : (n ! : ℝ) * integral01 (shifted m * shifted n) =
      (-1 : ℝ) ^ n * integral01 (derivative^[n] (shifted m) * F n) := by
    rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm, rodrigues]
    exact integral01_iterate _ _ _ (boundary n)
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  by_cases he : m = n
  · subst m
    rw [shifted_derivative_at_degree, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      F, integral01_F_general] at factor
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have hchoose : ((n + n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((n + n)! : ℝ) := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
    have hD : ((n + n)! : ℝ) ≠ 0 := by positivity
    simp only [ite_true]
    apply mul_left_cancel₀ hn
    rw [factor, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
    rw [show (-1 : ℝ) ^ n *
        ((-1 : ℝ) ^ n * ((n + n).choose n : ℝ) * (n ! : ℝ) *
          ((n ! : ℝ) * (n ! : ℝ) / (((n : ℝ) + n + 1) * (↑((n + n)!) : ℝ)))) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
        (((n + n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ)) * (n ! : ℝ) /
          (((n : ℝ) + n + 1) * (↑((n + n)!) : ℝ)) by ring]
    rw [hsign, one_mul, hchoose]
    field_simp
    ring
  · have hz : derivative^[n] (shifted m) = 0 := by
      apply iterate_derivative_eq_zero_of_degree_lt
      rw [show (shifted m).degree = m from shiftedSeq.degree_eq m]
      exact_mod_cast (show m < n by omega)
    rw [hz, zero_mul, map_zero, mul_zero] at factor
    simp only [he, ite_false]
    exact (mul_eq_zero.mp factor).resolve_left hn

private theorem integral01_eq_constant :
    integral01 = constantCoord shiftedSeq := by
  apply (markedBasis shiftedSeq).ext
  intro n
  simp only [markedBasis_apply, constantCoord_apply]
  change integral01 (shifted n) = _
  have e := shiftedLegendre_orthogonality 0 n
  rw [shifted_zero, one_mul] at e
  by_cases h : n = 0
  · subst n
    simpa using e
  · simpa [h, Ne.symm h] using e

private def affine : ℝ[X] := C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ)

/-- Normalized Legendre polynomials, in the original physical variable. -/
private def legendre : Polynomial.Sequence ℝ where
  elems' n := (shifted n).comp affine
  degree_eq' n := by
    have ha : affine.degree = 1 := degree_linear (by norm_num)
    rw [degree_comp (by rw [ha]; exact zero_lt_one), ha, mul_one]
    exact shiftedSeq.degree_eq n

private def unshift : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p.comp affine
  map_add' _ _ := add_comp
  map_smul' a p := smul_comp a p affine

private theorem constantCoord_unshift :
    (constantCoord legendre).comp unshift =
      constantCoord shiftedSeq := by
  apply (markedBasis shiftedSeq).ext
  intro n
  simp only [markedBasis_apply, LinearMap.comp_apply, constantCoord_apply]
  change constantCoord legendre (legendre n) = _
  simp

/-- Concrete degree-zero Legendre coefficient of every product. -/
private theorem legendre_return (m n : ℕ) :
    constantCoord legendre (legendre m * legendre n) =
      if m = n then ((2 : ℝ) * n + 1)⁻¹ else 0 := by
  change constantCoord legendre ((shifted m).comp affine * (shifted n).comp affine) = _
  rw [← mul_comp]
  have e := DFunLike.congr_fun constantCoord_unshift (shifted m * shifted n)
  change constantCoord legendre ((shifted m * shifted n).comp affine) =
    constantCoord shiftedSeq (shifted m * shifted n) at e
  rw [e, ← integral01_eq_constant]
  exact shiftedLegendre_orthogonality m n

/-- Endpoint normalization for the Legendre family. -/
private theorem legendre_eval_one (n : ℕ) : (legendre n).eval 1 = 1 := by
  change ((shifted n).comp affine).eval 1 = 1
  rw [eval_comp, show affine.eval 1 = 0 by norm_num [affine],
    ← coeff_zero_eq_eval_zero, shifted, coeff_map, coeff_shiftedLegendre]
  simp

private theorem affine_natDegree : affine.natDegree = 1 :=
  natDegree_linear (by norm_num)

private theorem affine_leadingCoeff : affine.leadingCoeff = (-1 / 2 : ℝ) :=
  leadingCoeff_linear (by norm_num)

private theorem shifted_leadingCoeff (n : ℕ) :
    (shiftedLegendre n).leadingCoeff = (-1 : ℤ) ^ n * (Nat.centralBinom n : ℤ) := by
  rw [← coeff_natDegree, natDegree_shiftedLegendre, coeff_shiftedLegendre]
  simp [Nat.centralBinom, two_mul]

private theorem legendre_leadingCoeff (n : ℕ) :
    (legendre n).leadingCoeff = (Nat.centralBinom n : ℝ) / 2 ^ n := by
  change ((shifted n).comp affine).leadingCoeff = _
  rw [shifted, leadingCoeff_comp (by simp [affine_natDegree]),
    leadingCoeff_map_of_injective Int.cast_injective, shifted_leadingCoeff,
    natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre, affine_leadingCoeff]
  change (((-1 : ℤ) ^ n * (Nat.centralBinom n : ℤ) : ℤ) : ℝ) * (-1 / 2 : ℝ) ^ n = _
  push_cast
  calc
    _ = (Nat.centralBinom n : ℝ) * (((-1 : ℝ) * (-1 / 2)) ^ n) := by
      rw [mul_pow]
      ring
    _ = _ := by
      rw [show (-1 : ℝ) * (-1 / 2) = 1 / 2 by norm_num, div_pow, one_pow, mul_one_div]

private abbrev S := legendre
private abbrev B := markedBasis S
private abbrev C₀ := constantCoord S

private theorem B_eq (n : ℕ) : B n = S n := markedBasis_apply _ n

private theorem S_zero : S 0 = 1 := by
  change ((shifted 0).comp affine) = 1
  simp [shifted, shiftedLegendre]

private theorem S_one : S 1 = X := by
  change (((shiftedLegendre 1).map (Int.castRingHom ℝ)).comp
    (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ))) = X
  norm_num [shiftedLegendre, Finset.sum_range_succ, monomial_one_right_eq_X_pow, mul_comp]
  have hc : C (1/2 : ℝ) * (2 : ℝ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul]
    norm_num
  linear_combination hc * (X - 1)

private theorem support_le (p : ℝ[X]) {d : ℕ} (hp : p.degree ≤ d) :
    ((B.repr p).support : Set ℕ) ⊆ Set.Iic d := by
  refine B.repr_support_subset_of_mem_span (Set.Iic d) ?_
  have hb : (⇑B : ℕ → ℝ[X]) = ⇑S := funext B_eq
  rw [hb, S.span_degreeLE (fun n _ =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero n)))]
  exact Polynomial.mem_degreeLE.mpr hp

private theorem read_top (p : ℝ[X]) {d : ℕ} (hp : p.degree ≤ d) :
    p.coeff d = B.repr p d * (S d).leadingCoeff := by
  have hsp := support_le p hp
  have hs : (∑ i ∈ (B.repr p).support, B.repr p i • B i) = p := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr p
  calc
    p.coeff d = (∑ i ∈ (B.repr p).support, B.repr p i • B i).coeff d :=
      congrArg (fun q : ℝ[X] => q.coeff d) hs.symm
    _ = ∑ i ∈ (B.repr p).support, B.repr p i * (B i).coeff d := by
      simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_eq_single d]
      · rw [B_eq, ← coeff_natDegree, S.natDegree_eq]
      · intro i hi hne
        have hil : i < d := lt_of_le_of_ne (hsp hi) hne
        rw [B_eq, coeff_eq_zero_of_natDegree_lt (p := S i) (by simpa using hil), mul_zero]
      · intro hn
        rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

private theorem mulX_deg (n : ℕ) : (X * S n).degree = ↑(n + 1) := by
  rw [degree_mul, degree_X, S.degree_eq]
  norm_cast
  omega

private theorem coupling (p : ℝ[X]) (j : ℕ) :
    C₀ (p * S j) = B.repr p j * (1 / (2 * (j : ℝ) + 1)) := by
  let L : ℝ[X] →ₗ[ℝ] ℝ := C₀.comp (LinearMap.mulRight ℝ (S j))
  let R : ℝ[X] →ₗ[ℝ] ℝ := (1 / (2 * (j : ℝ) + 1)) • B.coord j
  have h : L = R := by
    apply B.ext
    intro k
    change C₀ (B k * S j) = (1 / (2 * (j : ℝ) + 1)) * B.repr (B k) j
    rw [B.repr_self_apply, B_eq, legendre_return]
    by_cases e : k = j <;> simp [e]
  have e := DFunLike.congr_fun h p
  change C₀ (p * S j) = (1 / (2 * (j : ℝ) + 1)) * B.repr p j at e
  exact e.trans (mul_comm _ _)

private theorem upper (n : ℕ) : B.repr (X * S n) (n+1) = ((n : ℝ)+1)/(2*n+1) := by
  have hnat : (X * S n).natDegree = n+1 := natDegree_eq_of_degree_eq_some (mulX_deg n)
  have h : (X * S n).leadingCoeff = B.repr (X * S n) (n+1) * (S (n+1)).leadingCoeff := by
    rw [← coeff_natDegree, hnat]
    exact read_top (X * S n) (mulX_deg n).le
  rw [leadingCoeff_mul, leadingCoeff_X, one_mul, legendre_leadingCoeff,
    legendre_leadingCoeff, pow_succ] at h
  have hb (k : ℕ) : 0 < (k.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  have hstep := congrArg (fun e : ℕ => (e : ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at hstep
  have hr : (n.centralBinom : ℝ) / 2^n =
      (((n : ℝ)+1)/(2*n+1))*(((n+1).centralBinom : ℝ)/(2^n*2)) := by
    field_simp
    nlinarith
  have hn : ((n+1).centralBinom : ℝ) / (2^n*2) ≠ 0 := div_ne_zero (hb _).ne' (by positivity)
  exact mul_right_cancel₀ hn (h.symm.trans hr)

private theorem symmetric_X (n j : ℕ) :
    B.repr (X * S n) j * (1 / (2 * (j : ℝ) + 1)) =
      B.repr (X * S j) n * (1 / (2 * (n : ℝ) + 1)) := by
  rw [← coupling, ← coupling, mul_right_comm]

private theorem off_band (n j : ℕ) (hup : n+1 < j ∨ j+1 < n) :
    B.repr (X * S n) j = 0 := by
  have hzero (a b : ℕ) (hab : a+1 < b) : B.repr (X * S a) b = 0 := by
    apply Finsupp.notMem_support_iff.mp
    exact fun h => (not_le_of_gt hab) (support_le _ (mulX_deg a).le h)
  rcases hup with h | h
  · exact hzero _ _ h
  · have e := symmetric_X n j
    rw [hzero _ _ h, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (by positivity)

private theorem lower (n : ℕ) :
    B.repr (X * S (n+1)) n = ((n : ℝ)+1)/(2*(n+1)+1) := by
  have he := symmetric_X (n+1) n
  rw [upper] at he
  push_cast at he
  field_simp at he ⊢
  exact he

/-- The affine shift from Mathlib's shifted Legendre family obeys the ordinary
Bonnet recurrence. Orthogonality and the leading degrees determine its off-diagonal rows. -/
private theorem shifted_bonnet (n : ℕ) :
    ((n : ℝ)+2) • S (n+2) =
      (2*((n : ℝ)+1)+1) • (X * S (n+1)) - ((n : ℝ)+1) • S n := by
  let a := ((n : ℝ)+2)/(2*(n+1)+1)
  let c := ((n : ℝ)+1)/(2*(n+1)+1)
  let b := B.repr (X * S (n+1)) (n+1)
  have h : X * S (n+1) = a • S (n+2) + b • S (n+1) + c • S n := by
    apply B.repr.injective
    ext j
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    simp only [← B_eq, B.repr_self_apply]
    by_cases h₂ : j = n+2
    · subst j
      simp only [B_eq, a, show n+1 ≠ n+2 by omega, show n ≠ n+2 by omega, ite_false,
        ite_true, mul_one, mul_zero, add_zero]
      simpa only [Nat.cast_add, Nat.cast_one, show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] using upper (n+1)
    by_cases h₁ : j = n+1
    · subst j
      simp [b]
    by_cases h₀ : j = n
    · subst j
      simpa [c, show n ≠ n+2 by omega, show n ≠ n+1 by omega] using lower n
    rw [B_eq, off_band (n+1) j (by omega)]
    simp [Ne.symm h₂, Ne.symm h₁, Ne.symm h₀]
  have e := congrArg (fun p : ℝ[X] => p.eval 1) h
  simp only [eval_mul, eval_X, eval_add, eval_smul, smul_eq_mul, legendre_eval_one,
    mul_one] at e
  have hac : a + c = 1 := by dsimp [a,c]; field_simp; ring
  have hb : b = 0 := by linarith
  rw [hb, zero_smul, add_zero] at h
  have hmA : (2*((n : ℝ)+1)+1)*a = (n : ℝ)+2 := by dsimp [a]; field_simp
  have hmC : (2*((n : ℝ)+1)+1)*c = (n : ℝ)+1 := by dsimp [c]; field_simp
  rw [h, smul_add, smul_smul, smul_smul, hmA, hmC, add_sub_cancel_right]

private theorem affine_eval_eq_recurrence (p : ℝ) (n : ℕ) : (S n).eval p = evalRecurrence p n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [S_zero, evalRecurrence]
  | one => simp [S_one, evalRecurrence]
  | more n ih₀ ih₁ =>
    have he := congrArg (fun q : ℝ[X] => q.eval p) (shifted_bonnet n)
    simp only [eval_mul, eval_X, eval_smul, smul_eq_mul, eval_sub, ih₀, ih₁] at he
    rw [evalRecurrence]
    simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one, ← he]
    field_simp

/-- The recurrence gives Mathlib's shifted Legendre atom in the original coordinate. -/
theorem evalRecurrence_eq_shiftedLegendre (p : ℝ) (n : ℕ) :
    evalRecurrence p n =
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1-p)/2) := by
  rw [← affine_eval_eq_recurrence]
  change ((shifted n).comp affine).eval p = (shifted n).eval ((1-p)/2)
  rw [eval_comp]
  congr 1
  simp [affine]
  ring

/-- Each normalized Legendre atom is continuous in the real parameter. -/
theorem evalRecurrence_continuous (n : ℕ) : Continuous fun p : ℝ => evalRecurrence p n := by
  simp_rw [evalRecurrence_eq_shiftedLegendre]
  exact (shifted n).continuous.comp (by fun_prop)

/-- Orthogonality on `[-1, 1]` for the atoms of the recurrence.
The squared integral norm of degree `n` is `2 / (2 * n + 1)`. -/
theorem evalRecurrence_integral_mul (m n : ℕ) :
    (∫ p in (-1 : ℝ)..1, evalRecurrence p m * evalRecurrence p n) =
      if m = n then 2 / (2*(n : ℝ)+1) else 0 := by
  simp_rw [evalRecurrence_eq_shiftedLegendre]
  change (∫ p in (-1 : ℝ)..1, (shifted m).eval ((1-p)/2) *
    (shifted n).eval ((1-p)/2)) = _
  have h := intervalIntegral.integral_comp_mul_add
    (f := fun p => (shifted m).eval p * (shifted n).eval p) (a := (-1 : ℝ)) (b := (1 : ℝ))
    (c := (-1/2 : ℝ)) (by norm_num) (1/2)
  norm_num at h
  simp_rw [show ∀ (p : ℝ), (1-p)/2 = -(1 / 2 * p) + 1 / 2 by
    intro p; ring]
  rw [h, intervalIntegral.integral_symm (a := 0) (b := 1)]
  have hshift := shiftedLegendre_orthogonality m n
  change (∫ p in (0 : ℝ)..1, (shifted m * shifted n).eval p) =
    (if m = n then (2*(n : ℝ)+1)⁻¹ else 0) at hshift
  simp only [eval_mul] at hshift
  rw [hshift]
  split <;> simp [div_eq_mul_inv]

private abbrev P (s : ℝ) (n : ℕ) : ℝ := evalRecurrence s n

private theorem recurrence (s : ℝ) (n : ℕ) :
    P s (n+2) = s * P s (n+1) + (((n:ℝ)+1)/(n+2)) * (s * P s (n+1) - P s n) := by
  change ((n + 2 : ℚ)⁻¹) • (((2 * (n + 1) + 1 : ℚ)) • (s * P s (n + 1)) -
      (n + 1 : ℚ) • P s n) = _
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
  field_simp
  ring

/-- The recurrence damps the second square in this quadratic expression at each step. -/
private theorem energy (s : ℝ) (n : ℕ) :
    (1-s^2) * P s (n+1)^2 + (s * P s (n+1) - P s n)^2 ≤ 1-s^2 := by
  induction n with
  | zero =>
    change (1-s^2) * s^2 + (s*s-1)^2 ≤ 1-s^2
    nlinarith
  | succ n ih =>
    let a := ((n:ℝ)+1)/(n+2)
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by dsimp [a]; apply (div_le_one (by positivity)).2; linarith
    have hsq : a^2 ≤ 1 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
    change (1-s^2) * P s (n+2)^2 + (s * P s (n+2) - P s (n+1))^2 ≤ _
    rw [recurrence s n]
    change (1-s^2) * (s * P s (n+1) + a * (s * P s (n+1) - P s n))^2 + _ ≤ _
    calc
      _ = (1-s^2) * P s (n+1)^2 + a^2 * (s * P s (n+1) - P s n)^2 := by dsimp [a]; ring
      _ ≤ (1-s^2) * P s (n+1)^2 + (s * P s (n+1) - P s n)^2 := by
        gcongr
        simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg (s * P s (n+1) - P s n))
      _ ≤ _ := ih

/-- Each normalized Legendre atom has absolute value at most one on `[-1, 1]`. -/
theorem evalRecurrence_abs_le_one {s : ℝ} (hs : |s| ≤ 1) (n : ℕ) : |evalRecurrence s n| ≤ 1 := by
  change |P s n| ≤ 1
  have h := abs_le.mp hs
  by_cases hed : s^2 = 1
  · have hseq (k : ℕ) : P s k = s^k ∧ P s (k+1) = s^(k+1) := by
      induction k with
      | zero => simp [P, evalRecurrence]
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [recurrence, ih.1, ih.2, pow_succ s k]
        rw [show s*(s^k*s) = s^k by linear_combination s^k * hed]
        simp [pow_succ, mul_assoc, ← pow_two, hed]
    rw [(hseq n).1, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs
  · have hw0 : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1+s by linarith [h.1])]
    have hw : 0 < 1-s^2 := sub_pos.mpr (lt_of_le_of_ne hw0 hed)
    cases n with
    | zero => norm_num [P, evalRecurrence]
    | succ k =>
      have he := energy s k
      have hsq : P s (k+1)^2 ≤ 1 := by
        apply (le_of_mul_le_mul_left ?_ hw)
        nlinarith [sq_nonneg (s * P s (k+1) - P s k)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end
end RadiiPolynomial.Legendre
