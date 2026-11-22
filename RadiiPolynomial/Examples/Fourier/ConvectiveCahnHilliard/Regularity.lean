import RadiiPolynomial.Examples.Fourier.ConvectiveCahnHilliard.Problem
import RadiiPolynomial.Analysis.Norm.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Original CCH coefficients to a classical profile

The fourth-order denominator and chemical-potential bootstrap are specific to
this model. Fourier moments and ordinary realization derivatives are supplied
by the model-independent Fourier realization API.
-/

open scoped ENNReal NNReal DiscreteConvolution ContDiff ComplexConjugate
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier

noncomputable section
namespace RadiiPolynomial.Examples.ConvectiveCahnHilliard

/-- Recover fourth-order regularity from the chemical potential and its first integral.
The constant `m` is the integration constant contributed by the zero mode of the quadratic rate. -/

private theorem finish_chemical (D ε m : ℝ) (u b : ℝ → ℝ) (hu : ContDiff ℝ 2 u)
    (hb : ∀ t, HasDerivAt b (D / 2 * (u t ^ 2 - m) - ε * Real.sin t) t)
    (hchem : b = fun t => u t ^ 3 - u t - (1 / 2 : ℝ) * deriv (deriv u) t) :
    ContDiff ℝ 4 u ∧ Steady D ε u := by
  have hu' : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hb' : deriv b = fun t => D / 2 * (u t ^ 2 - m) - ε * Real.sin t :=
    funext fun t => (hb t).deriv
  have hb2 : ContDiff ℝ 2 b := by
    apply (contDiff_succ_iff_deriv (n := 1)).2
    refine ⟨fun t => (hb t).differentiableAt, by simp, ?_⟩
    rw [hb']
    fun_prop
  have hsolve : deriv (deriv u) = fun t => 2 * (u t ^ 3 - u t - b t) := by
    funext t
    have eqn := congrFun hchem t
    linarith
  have h4 : ContDiff ℝ 4 u := by
    apply (contDiff_succ_iff_deriv (n := 3)).2
    refine ⟨hu', by simp, ?_⟩
    apply (contDiff_succ_iff_deriv (n := 2)).2
    refine ⟨hu.differentiable_deriv_two, by simp, ?_⟩
    rw [hsolve]
    fun_prop
  refine ⟨h4, ?_⟩
  intro t
  change deriv (deriv (fun x => u x ^ 3 - u x - (1 / 2 : ℝ) * deriv (deriv u) x)) t -
    D * u t * deriv u t + ε * Real.cos t = 0
  rw [← hchem, hb']
  have hr := (((hu' t).hasDerivAt.pow 2).sub_const m).const_mul (D / 2)
  have ht := hr.sub ((Real.hasDerivAt_sin t).const_mul ε)
  have hd : deriv (fun x => D / 2 * (u x ^ 2 - m) - ε * Real.sin x) t = _ := ht.deriv
  rw [hd]
  ring

/-- The unit-weight physical carrier has absolutely summable coefficients. -/
theorem summable_coeff (a : X) : Summable fun n => ‖coeff a n‖ :=
  summable_norm_coeff_one (c := 1) one_pos
    (fun n => by rw [WeightedScalar.fiberTrivialization_weight]; exact le_rfl) a

private theorem cos_moment_zero : Summable fun n => ‖cosCoeff n‖ :=
  summable_norm_iterate_derivCoeff_cosCoeff 0

private theorem cos_moment_one : Summable fun n => ‖derivCoeff cosCoeff n‖ :=
  summable_norm_iterate_derivCoeff_cosCoeff 1

private theorem summable_square (a : X) : Summable fun n => ‖square a n‖ :=
  RadiiPolynomial.DiscreteConvolution.summable_norm_addRingConvolution
    (summable_coeff a) (summable_coeff a)

private theorem summable_cube (a : X) : Summable fun n => ‖cube a n‖ :=
  RadiiPolynomial.DiscreteConvolution.summable_norm_addRingConvolution
    (summable_square a) (summable_coeff a)

private def muPDE (n : ℤ) : ℂ := (n : ℂ) ^ 2 - (n : ℂ) ^ 4 / 2

private theorem mu_lower (n : ℤ) : (n : ℝ) ^ 4 ≤ 4 * ‖muPDE n‖ := by
  have hc : muPDE n = (((n : ℝ) ^ 2 - (n : ℝ) ^ 4 / 2 : ℝ) : ℂ) := by
    unfold muPDE
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  by_cases hn : n = 0
  · subst n
    norm_num
  have hs : (n : ℝ) ^ 2 = 1 ∨ 4 ≤ (n : ℝ) ^ 2 := by
    have h : n = 1 ∨ n = -1 ∨ 2 ≤ n ∨ n ≤ -2 := by omega
    rcases h with h | h | h | h
    · subst n
      norm_num
    · subst n
      norm_num
    · have h' : 2 ≤ (n : ℝ) := by exact_mod_cast h
      right
      nlinarith [sq_nonneg ((n : ℝ) - 2)]
    · have h' : (n : ℝ) ≤ -2 := by exact_mod_cast h
      right
      nlinarith [sq_nonneg ((n : ℝ) + 2)]
  rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
  rcases hs with h | h
  · rw [h]
    norm_num
  · rw [abs_of_nonpos (by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 2)])]
    nlinarith [mul_nonneg (le_trans (by norm_num) h) (sub_nonneg.mpr h)]

private abbrev NonzeroModeEquations (D ε : ℝ) (a : X) : Prop :=
  ∀ n : ℤ, n ≠ 0 →
    ((n : ℂ) ^ 2 - (n : ℂ) ^ 4 / 2) * coeff a n -
      (Complex.I * (D : ℂ) * n / 2) * square a n - (n : ℂ) ^ 2 * cube a n +
      (ε : ℂ) * cosCoeff n = 0

private theorem d2_point_bound (D ε : ℝ) (a : X)
    (he : NonzeroModeEquations D ε a) (n : ℤ) :
    ‖derivCoeff (derivCoeff (coeff a)) n‖ ≤
      4 * ((|D| / 2) * ‖square a n‖ + ‖cube a n‖ + |ε| * ‖cosCoeff n‖) := by
  have hnorm : ‖derivCoeff (derivCoeff (coeff a)) n‖ = (n : ℝ) ^ 2 * ‖coeff a n‖ := by
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply, sq_abs] using
      norm_iterate_derivCoeff (coeff a) 2 n
  rw [hnorm]
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    positivity
  have h1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn2 : 0 < (n : ℝ) ^ 2 := by
    exact sq_pos_of_ne_zero (by exact_mod_cast hn)
  have h2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
  have h3 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
  have hEq : muPDE n * coeff a n =
      (Complex.I * (D : ℂ) * n / 2) * square a n +
        (n : ℂ) ^ 2 * cube a n - (ε : ℂ) * cosCoeff n := by
    have h := he n hn
    change ((n : ℂ) ^ 2 - (n : ℂ) ^ 4 / 2) * coeff a n = _
    linear_combination h
  have hb : ‖muPDE n‖ * ‖coeff a n‖ ≤
      (n : ℝ) ^ 2 * ((|D| / 2) * ‖square a n‖ + ‖cube a n‖ + |ε| * ‖cosCoeff n‖) := by
    calc
      _ = ‖muPDE n * coeff a n‖ := (norm_mul _ _).symm
      _ = ‖(Complex.I * (D : ℂ) * n / 2) * square a n +
          (n : ℂ) ^ 2 * cube a n - (ε : ℂ) * cosCoeff n‖ := congrArg norm hEq
      _ ≤ ‖(Complex.I * (D : ℂ) * n / 2) * square a n‖ +
          ‖(n : ℂ) ^ 2 * cube a n‖ + ‖(ε : ℂ) * cosCoeff n‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = |(n : ℝ)| * ((|D| / 2) * ‖square a n‖) +
          (n : ℝ) ^ 2 * ‖cube a n‖ + |ε| * ‖cosCoeff n‖ := by
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
          ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        norm_num
        ring
      _ ≤ (n : ℝ) ^ 2 * ((|D| / 2) * ‖square a n‖) +
          (n : ℝ) ^ 2 * ‖cube a n‖ + (n : ℝ) ^ 2 * (|ε| * ‖cosCoeff n‖) := by
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right h3 (by positivity)) le_rfl)
          (le_mul_of_one_le_left (by positivity) h2)
      _ = _ := by ring
  have hl := mul_le_mul_of_nonneg_right (mu_lower n) (norm_nonneg (coeff a n))
  apply (mul_le_mul_iff_right₀ hn2).mp
  nlinarith

private theorem summable_d2 (D ε : ℝ) (a : X)
    (he : NonzeroModeEquations D ε a) :
    Summable fun n => ‖derivCoeff (derivCoeff (coeff a)) n‖ := by
  have hm := (((summable_square a).mul_left (|D| /2)).add
    (summable_cube a)).add ((cos_moment_zero).mul_left |ε|)
  exact (hm.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _) (d2_point_bound D ε a he)

/-- Fourier coefficients of the chemical potential `u³ − u − uₓₓ/2`. Its zero mode is
not fixed: differentiating the potential removes this additive integration constant. -/
private def chemical (a : X) : ℤ → ℂ :=
  cube a - coeff a - ((1 / 2 : ℝ) : ℂ) • derivCoeff (derivCoeff (coeff a))

/-- Coefficients of the first integral `D/2 · (u² − (u²)₀) − ε sin x`.
The constant `−D/2 · (u²)₀` makes its zero mode vanish, as required for a derivative. -/
private def chemicalRhs (D ε : ℝ) (a : X) : ℤ → ℂ :=
  ((D / 2 : ℝ) : ℂ) • (square a - Pi.single 0 (square a 0)) +
    (ε : ℂ) • derivCoeff cosCoeff

private theorem cos_support_identity (n : ℤ) : (n : ℂ) ^ 2 * cosCoeff n = cosCoeff n := by
  unfold cosCoeff
  split_ifs with hn
  · rcases hn with h | h <;> subst n <;> norm_num
  · simp

private theorem chemical_deriv (D ε : ℝ) (a : X)
    (he : NonzeroModeEquations D ε a) (n : ℤ) :
    derivCoeff (chemical a) n = chemicalRhs D ε a n := by
  by_cases hn : n = 0
  · subst n
    simp [chemicalRhs, derivCoeff]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : Complex.I * (n : ℂ) *
      (derivCoeff (chemical a) n - chemicalRhs D ε a n) = 0 := by
    simp only [chemical, chemicalRhs, derivCoeff, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, hn, ite_false, sub_zero]
    push_cast
    linear_combination (norm := ring_nf) (he n hn) + (ε : ℂ) * cos_support_identity n
    norm_num [Complex.I_sq, Complex.I_pow_four]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero Complex.I_ne_zero hnC))

private theorem chemicalRhs_parts_summable (D ε : ℝ) (a : X) :
    (Summable fun n : ℤ =>
      ‖((((D / 2 : ℝ) : ℂ) • (square a - Pi.single 0 (square a 0)) : ℤ → ℂ) n)‖) ∧
      (Summable fun n : ℤ => ‖(((ε : ℂ) • derivCoeff cosCoeff : ℤ → ℂ) n)‖) := by
  constructor
  · have hs := NormHelpers.summable_norm_sub (summable_square a)
      (summable_norm_single 0 (square a 0))
    simpa only [Pi.smul_apply, norm_smul] using (hs.mul_left (‖((D / 2 : ℝ) : ℂ)‖))
  · simpa only [Pi.smul_apply, norm_smul] using (cos_moment_one.mul_left (‖(ε : ℂ)‖))

private theorem summable_chemicalRhs (D ε : ℝ) (a : X) :
    Summable fun n => ‖chemicalRhs D ε a n‖ :=
  NormHelpers.summable_norm_add (chemicalRhs_parts_summable D ε a).1
    (chemicalRhs_parts_summable D ε a).2

private theorem summable_dchemical (D ε : ℝ) (a : X)
    (he : NonzeroModeEquations D ε a) :
    Summable fun n => ‖derivCoeff (chemical a) n‖ := by
  simpa only [chemical_deriv D ε a he] using summable_chemicalRhs D ε a

private theorem square_realization (a : X)
    (hs : ∀ n, coeff a (-n) = starRingEnd ℂ (coeff a n)) (t : ℝ) :
    realization (square a) t = (((profile a t) ^ 2 : ℝ) : ℂ) := by
  have hu : realization (coeff a) t = (profile a t : ℂ) :=
    (ofReal_realRealization hs t).symm
  have h := realization_addRingConvolution (summable_coeff a) (summable_coeff a) t
  rw [hu] at h
  simpa only [square, Complex.ofReal_pow, Complex.ofReal_mul, pow_two] using h

private theorem cube_realization (a : X)
    (hs : ∀ n, coeff a (-n) = starRingEnd ℂ (coeff a n)) (t : ℝ) :
    realization (cube a) t = (((profile a t) ^ 3 : ℝ) : ℂ) := by
  have hu : realization (coeff a) t = (profile a t : ℂ) :=
    (ofReal_realRealization hs t).symm
  have h := realization_addRingConvolution (summable_square a) (summable_coeff a) t
  rw [square_realization a hs t, hu] at h
  simpa only [cube, Complex.ofReal_pow, Complex.ofReal_mul, pow_succ, pow_zero, mul_one, one_mul] using h

private theorem real_cos (t : ℝ) : realRealization cosCoeff t = Real.cos t := by
  rw [realRealization, realization_cosCoeff, Complex.ofReal_re]

private theorem real_dcos (t : ℝ) : realRealization (derivCoeff cosCoeff) t = -Real.sin t := by
  have h := hasDerivAt_realRealization cos_moment_one t
  rw [funext real_cos] at h
  exact h.unique (Real.hasDerivAt_cos t)

/-- Real realization of the chemical potential. Its derivative is the first integral
with constant `−D/2 · Re((u²)₀)`; its own additive constant does not enter the steady equation. -/
private def potential (a : X) : ℝ → ℝ := realRealization (chemical a)

private theorem potential_eq (D ε : ℝ) (a : X)
    (he : NonzeroModeEquations D ε a)
    (hs : ∀ n, coeff a (-n) = starRingEnd ℂ (coeff a n)) :
    potential a = fun t => (profile a t) ^ 3 - profile a t -
      (1 / 2 : ℝ) * deriv (deriv (profile a)) t := by
  have h2 := summable_d2 D ε a he
  have hd : deriv (deriv (profile a)) =
      realRealization (derivCoeff (derivCoeff (coeff a))) := by
    have hr := iteratedDeriv_realRealization (c := coeff a) (k := 2) h2
    simpa only [profile, iteratedDeriv_succ, iteratedDeriv_zero,
      Function.iterate_succ_apply, Function.iterate_zero_apply] using hr
  funext t
  have hu : realization (coeff a) t = (profile a t : ℂ) :=
    (ofReal_realRealization hs t).symm
  change (realization (cube a - coeff a - ((1 / 2 : ℝ) : ℂ) •
    derivCoeff (derivCoeff (coeff a))) t).re = _
  have hscaled : Summable fun n =>
      ‖(((1 / 2 : ℝ) : ℂ) • derivCoeff (derivCoeff (coeff a)) : ℤ → ℂ) n‖ := by
    simpa only [Pi.smul_apply, norm_smul] using h2.mul_left (‖((1 / 2 : ℝ) : ℂ)‖)
  rw [realization_sub (NormHelpers.summable_norm_sub (summable_cube a) (summable_coeff a))
      hscaled,
    realization_sub (summable_cube a) (summable_coeff a), realization_smul,
    cube_realization a hs t, hu]
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hd]
  rfl

private theorem potential_deriv (D ε : ℝ) (a : X)
    (he : NonzeroModeEquations D ε a)
    (hs : ∀ n, coeff a (-n) = starRingEnd ℂ (coeff a n)) (t : ℝ) :
    HasDerivAt (potential a)
      ((D / 2) * ((profile a t) ^ 2 - (square a 0).re) - ε * Real.sin t) t := by
  have hd := hasDerivAt_realRealization (summable_dchemical D ε a he) t
  have hr : realRealization (derivCoeff (chemical a)) t =
      (D / 2) * ((profile a t) ^ 2 - (square a 0).re) - ε * Real.sin t := by
    rw [show derivCoeff (chemical a) = chemicalRhs D ε a from funext (chemical_deriv D ε a he)]
    change (realization (chemicalRhs D ε a) t).re = _
    obtain ⟨hfirst, hsecond⟩ := chemicalRhs_parts_summable D ε a
    rw [chemicalRhs, realization_add hfirst hsecond,
      realization_smul, realization_sub (summable_square a) (summable_norm_single _ _),
      realization_single, realization_smul, square_realization a hs t]
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, Complex.add_re,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    change (D / 2) * ((profile a t) ^ 2 - (square a 0).re) +
      ε * realRealization (derivCoeff cosCoeff) t = _
    rw [real_dcos]
    ring
  rw [hr] at hd
  exact hd

/-- Every conjugate-symmetric ℓ¹ coefficient solution of the fixed convective Cahn–Hilliard
nonzero-mode profile equations gives a real C⁴ classical steady profile.
Neither a prescribed mean nor certificate parameter bounds are needed. -/
theorem classical_of_coeff (D ε : ℝ) (a : X)
    (hz : ∀ n : ℤ, n ≠ 0 →
      ((n : ℂ) ^ 2 - (n : ℂ) ^ 4 / 2) * coeff a n -
        (Complex.I * (D : ℂ) * n / 2) * square a n - (n : ℂ) ^ 2 * cube a n +
        (ε : ℂ) * cosCoeff n = 0)
    (hs : ∀ n : ℤ, coeff a (-n) = conj (coeff a n)) :
    ContDiff ℝ 4 (profile a) ∧ Steady D ε (profile a) := by
  exact finish_chemical D ε (square a 0).re (profile a) (potential a)
    (contDiff_realRealization_of_moment (c := coeff a) (k := 2) (summable_d2 D ε a hz))
    (potential_deriv D ε a hz hs) (potential_eq D ε a hz hs)

end RadiiPolynomial.Examples.ConvectiveCahnHilliard
