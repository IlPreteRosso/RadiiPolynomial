import Mathlib.Analysis.Calculus.Deriv.Comp
import RadiiPolynomial.Examples.Fourier.ComplexHeat.Numbers
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.Reality

/-!
Takayasu–Lessard–Jaquette–Okamoto, *Rigorous numerics for nonlinear heat equations in the complex
plane of time*, Numer. Math. 151 (2022), 693–750, §7.1, (7.2).
The observation and physical Fourier realization use the saved endpoint rows.
-/

open scoped ComplexConjugate ENNReal

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

open WeightedLp

/-- Spatial Fourier states with the paper's unweighted bilateral sum norm. -/
abbrev State := WeightedLp ℤ (WeightedScalar ℂ (fun _ : ℤ => (1 : ℝ))) 1

abbrev conjReflection : State →L[ℝ] State :=
  conjReflL (fun _ => rfl)

theorem state_norm_eq (a : State) : ‖a‖ = ∑' k : ℤ, ‖coeff a k‖ := by
  rw [lp.norm_eq_tsum_rpow (p := 1) (by norm_num)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  exact tsum_congr fun k => by rw [norm_apply_eq, WeightedScalar.fiberTrivialization_weight, mul_one]

theorem summable_coeff_norm (a : State) : Summable (fun k => ‖coeff a k‖) :=
  summable_norm_coeff_one zero_lt_one
    (fun k => by rw [WeightedScalar.fiberTrivialization_weight]) a

/-- Coefficients of the pointwise imaginary part, regarded as a complex Fourier series. -/
def imagPart : State →L[ℝ] State :=
  (-(Complex.I / 2)) • (ContinuousLinearMap.id ℝ State - conjReflection)

theorem coeff_imagPart (a : State) (k : ℤ) :
    coeff (imagPart a) k = -(Complex.I / 2) * (coeff a k - conj (coeff a (-k))) := by
  simp [imagPart, smul_eq_mul]

/-- Equation (7.2) before summing its Fourier series. -/
theorem coeff_imagPart_re_im (a : State) (k : ℤ) :
    coeff (imagPart a) k =
      ((coeff a k).im + (coeff a (-k)).im : ℝ) / 2 -
        Complex.I * (((coeff a k).re - (coeff a (-k)).re : ℝ) / 2) := by
  rw [coeff_imagPart]
  apply Complex.ext <;>
    simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;> ring

theorem norm_imagPart (a : State) :
    ‖imagPart a‖ = (1 / 2 : ℝ) * ‖a - conjReflection a‖ := by
  simp [imagPart, norm_smul, Complex.norm_I]

theorem norm_imagPart_le (a : State) : ‖imagPart a‖ ≤ ‖a‖ := by
  rw [norm_imagPart]
  have hh := norm_sub_le a (conjReflection a)
  rw [norm_conjReflL] at hh
  linarith

/-- The period-one profile uses angular argument 2πx. -/
def profile (a : State) (x : ℝ) : ℂ := Fourier.realization (coeff a) ((2 * Real.pi) * x)

theorem profile_conjReflection (a : State) (x : ℝ) :
    profile (conjReflection a) x = conj (profile a x) := by
  unfold profile Fourier.realization
  rw [Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [Equiv.neg_apply, coeff_conjReflL, neg_neg, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  ring

theorem profile_injective : Function.Injective profile := by
  intro a b hab
  apply ext_coeff
  apply sub_eq_zero.mp
  have hh : ∀ t : ℝ, Fourier.realization (coeff a) t = Fourier.realization (coeff b) t := by
    intro t
    have hx := congrFun hab (t / (2 * Real.pi))
    unfold profile at hx
    have hp : (2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have harg : (2 * Real.pi) * (t / (2 * Real.pi)) = t := by field_simp
    rwa [harg] at hx
  have hs : Summable (fun k => ‖(coeff a - coeff b) k‖) := by
    simpa only [coeff_sub] using summable_coeff_norm (a - b)
  apply Fourier.eq_zero_of_realization_eq_zero hs
  funext t
  rw [Fourier.realization_sub (summable_coeff_norm a) (summable_coeff_norm b), hh,
    sub_self, Pi.zero_apply]

/-- The actual Fourier initial rows of 50(1 − cos(2πx)) are fixed by conjugate reflection. -/
theorem initialData_fixed {a : State}
    (h : ∀ k : ℤ, coeff a k = if k = 0 then 50 else if k = 1 ∨ k = -1 then -25 else 0) :
    conjReflection a = a := by
  apply (conjReflL_eq_self_iff_coeff _ a).2
  intro k
  rw [h k, h (-k)]
  have hzero : -k = 0 ↔ k = 0 := by omega
  have hone : (-k = 1 ∨ -k = -1) ↔ (k = 1 ∨ k = -1) := by omega
  simp only [hzero, hone]
  split_ifs <;> norm_num [map_ofNat, map_neg, map_zero]

/-- Quantitative interval-to-observation transfer for a Fourier ℓ¹ ball. -/
theorem imagPart_margin {a approximation : State} {error margin : ℝ}
    (henclosure : ‖a - approximation‖ ≤ error)
    (hmargin : margin ≤ ‖imagPart approximation‖ - error) :
    margin ≤ ‖imagPart a‖ := by
  have h := norm_sub_le (imagPart approximation - imagPart a) (-imagPart a)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, ← map_sub] at h
  have hcontract := norm_imagPart_le (approximation - a)
  rw [norm_sub_rev approximation a] at hcontract
  linarith

/-- At the real endpoint z_C = 0.0145, read the numerical bounds from §7.1.
The conjugation relation identifies the endpoint of the reflected continuation.
The consequent describes the separation of the two realized endpoint profiles. -/
theorem paper_endpoint {upper lower approximation : State}
    (hreflected : lower = conjReflection upper)
    (henclosure : ‖upper - approximation‖ ≤ (5765 / 10000 : ℝ))
    (hmargin : (6604935 / 10000 : ℝ) ≤ ‖imagPart approximation‖ - 5765 / 10000) :
    (1320987 / 1000 : ℝ) ≤ ‖upper - lower‖ ∧
      ∃ x : ℝ, (profile upper x).im ≠ 0 ∧ profile upper x ≠ profile lower x := by
  have hm := imagPart_margin henclosure hmargin
  rw [norm_imagPart, ← hreflected] at hm
  refine ⟨by linarith, ?_⟩
  have hn : upper ≠ lower := fun he => by
    rw [he, sub_self, norm_zero] at hm
    linarith
  obtain ⟨x, hx⟩ : ∃ x, profile upper x ≠ profile lower x := by
    by_contra! h
    exact hn (profile_injective (funext h))
  refine ⟨x, ?_, hx⟩
  intro h
  apply hx
  rw [hreflected, profile_conjReflection]
  apply Complex.ext
  · simp
  · simp [h]


/-- The Fourier state whose finite support consists of the saved endpoint coordinates. -/
def endpointCenter : State :=
  ∑ k ∈ endpointModes, WeightedLp.single k
    ((endpointRow k).1 + Complex.I * (endpointRow k).2)

theorem coeff_endpointCenter (k : ℤ) :
    coeff endpointCenter k = (endpointRow k).1 + Complex.I * (endpointRow k).2 := by
  rw [endpointCenter, coeff_sum_single]
  split_ifs with hk
  · rfl
  · simp [endpointRow, hk]

/-- A rational lower bound on the imaginary profile observation. -/
theorem archive_observation_q :
    (24389180744016578168045 / 36893488147419103232 : ℚ) ≤
      ∑ k ∈ endpointModes, |((endpointRow k).2 + (endpointRow (-k)).2) / 2| := by
  native_decide

theorem archive_observation :
    (24389180744016578168045 / 36893488147419103232 : ℝ) ≤
      ‖imagPart endpointCenter‖ := by
  calc
    _ ≤ ∑ k ∈ endpointModes,
      |(((endpointRow k).2 : ℝ) + ((endpointRow (-k)).2 : ℝ)) / 2| := by
        have h := Rat.cast_le (K := ℝ).2 archive_observation_q
        push_cast at h
        exact h
    _ ≤ ∑ k ∈ endpointModes, ‖coeff (imagPart endpointCenter) k‖ := by
      apply Finset.sum_le_sum
      intro k _
      have h : (coeff (imagPart endpointCenter) k).re =
          (((endpointRow k).2 : ℝ) + ((endpointRow (-k)).2 : ℝ)) / 2 := by
        rw [coeff_imagPart_re_im, coeff_endpointCenter k, coeff_endpointCenter (-k)]
        simp
      rw [← h]
      exact Complex.abs_re_le_norm _
    _ ≤ ‖imagPart endpointCenter‖ := by
      rw [state_norm_eq]
      exact (summable_coeff_norm _).sum_le_tsum _ (fun i _ => norm_nonneg _)

end RadiiPolynomial.Examples.Fourier.ComplexHeat
