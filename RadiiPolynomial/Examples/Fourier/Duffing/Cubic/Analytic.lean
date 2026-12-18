import RadiiPolynomial.Examples.Fourier.Duffing.Cubic.Certificate
import RadiiPolynomial.Applications.Fourier.PolynomialReality
import RadiiPolynomial.Applications.Fourier.SystemTransfer

/-!
# Cubic Duffing on `ℓ²_{6/5}`: the real-analytic periodic solution

Function-space reading of `Certificate.lean`'s `duffing_cubic_l2_existsUnique`. The certified
coefficient zero `aTilde ∈ ℓ²_{6/5}` of the raw Fourier map
`F_n(a) = (−n² + i n/10 + 4) aₙ − (a ⋆ a ⋆ a)ₙ − bₙ` (`b_{±1} = 1/2`), unique in the closed ball
of radius `1/250000` around `ā`, is conjugate-symmetric and realizes `solution t = ∑ ãₙ e^{int}`:
a real-analytic `2π`-periodic solution of `u'' + u'/10 + 4u − u³ = cos t` on `ℝ`, with the
holomorphic extension `extension z = ∑ ãₙ e^{inz}` on the full strip `|Im z| < log (6/5)`.

Nothing structural is stated here. The cubic nonlinearity is the raw convolution polynomial of
`X₀ ^ 3` (`Monomial.multiConvCoeff_eq_rawEval_X_pow`), so the equation transfer is the polynomial
system transfer `SystemTransfer.system_transfer_real` at `L = 1`, `c₀ = 4`, `c₁ = 1/10`,
`c₂ = 1`, `f = X₀ ^ 3`, and the conjugate equivariance of the raw map is the polynomial face's
`PolynomialFace.rawEval_conjRefl`. Reality: the candidate `ā` is conjugate-symmetric
(`abar_sym_check`, one kernel decision on the existing data, and
`HeadFourierLeafQ.coeff_abar_neg`); the conjugate reflection `R` is an isometry fixing `ā`, so it
maps the certified zero to a zero in the same ball, which is the certified zero by uniqueness.
The uniqueness is among coefficient zeros in the `ℓ²_{6/5}` ball, as in
`duffing_cubic_l2_existsUnique`.
-/

open RadiiPolynomial.Fourier (cosineForcing coeff_cosineForcing_conj realization_cosineForcing)

open scoped ComplexConjugate

noncomputable section

namespace FourierDuffing.Cubic.Certificate

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.Monomial RadiiPolynomial.Certification.Fourier
  FourierDuffing.Cubic.Numbers MvPolyBridge
open RadiiPolynomial.Fourier.Duffing (duffing duffing_conj)
open RadiiPolynomial.Fourier.Quadratic (conjRefl coeff_conjRefl isometry_conjRefl)
open FourierDuffing.Certificate (ν₆₅)

/-- The centre's rational data are conjugate-symmetric on the head: `ā₋ₙ = conj āₙ` for
`|n| ≤ 10` (one kernel decision on the existing data). -/
theorem abar_sym_check : ∀ n ∈ idx leaf.N, leaf.abarQ (-n) = cconj (leaf.abarQ n) := by
  decide +kernel

/-- The certified coefficient zero of `duffing_cubic_l2_existsUnique`. -/
def aTilde : X₂ ℂ ν₆₅ := duffing_cubic_l2_existsUnique.exists.choose

/-- **The real solution** `u(t) = ∑ ãₙ e^{int}`. -/
def solution : ℝ → ℝ := Fourier.realRealization (coeff aTilde)

/-- **The holomorphic extension** `U(z) = ∑ ãₙ e^{inz}`. -/
def extension : ℂ → ℂ := Fourier.complexRealization (coeff aTilde)

/-- Every state of `ℓ²_{6/5}` has absolutely summable coefficients (`ν = 6/5 > 1`). -/
private theorem summable_coeff (z : X₂ ℂ ν₆₅) : Summable fun n => ‖coeff z n‖ :=
  (summable_moment_Y (incl z) zero_le_one one_lt_ν₆₅ 0).congr fun n => by
    rw [coeff_incl, pow_zero, one_mul, one_pow, mul_one]

/-- The centre is real: `R ā = ā`. -/
private theorem conjRefl_abar : conjRefl abar = abar :=
  (conjReflL_eq_self_iff_coeff _ abar).2 (leaf.coeff_abar_neg abar_sym_check)

/-- **The conjugate equivariance of the cubic map**, through the polynomial face at `X₀ ^ 3`:
`F(R a)ₙ = conj (F(a)₋ₙ)`. -/
private theorem rawF_conjRefl (a : X₂ ℂ ν₆₅) (n : ℤ) :
    rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) (conjRefl a) n =
      starRingEnd ℂ (rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) a (-n)) := by
  rw [rawF, rawF, multiConvCoeff_eq_rawEval_X_pow (summable_coeff _),
    Fourier.PolynomialFace.rawEval_conjRefl _ (fun _ => coeff a) _ fun _ k => coeff_conjRefl a k,
    ← multiConvCoeff_eq_rawEval_X_pow (summable_coeff a), coeff_conjRefl, map_sub, map_sub,
    map_mul, ← duffing_conj, ← coeff_cosineForcing_conj, neg_neg]

private theorem aTilde_spec :
    aTilde ∈ Metric.closedBall abar (1 / 250000) ∧
      (∀ n, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) aTilde n = 0) ∧
      conjRefl aTilde = aTilde ∧
      ∀ z ∈ Metric.closedBall abar (1 / 250000),
        (∀ n, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) z n = 0) → z = aTilde := by
  obtain ⟨hball, hzero⟩ : aTilde ∈ Metric.closedBall abar (1 / 250000) ∧
      ∀ n, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) aTilde n = 0 :=
    duffing_cubic_l2_existsUnique.exists.choose_spec
  have huniq : ∀ z ∈ Metric.closedBall abar (1 / 250000),
      (∀ n, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) z n = 0) → z = aTilde :=
    fun z hz hz0 => duffing_cubic_l2_existsUnique.unique ⟨hz, hz0⟩ ⟨hball, hzero⟩
  refine ⟨hball, hzero, huniq _ ?_ fun n => ?_, huniq⟩
  · rw [Metric.mem_closedBall, ← conjRefl_abar, isometry_conjRefl.dist_eq]
    exact hball
  · rw [rawF_conjRefl, hzero, map_zero]

private theorem coeff_incl_aTilde : coeff (incl aTilde) = coeff aTilde := funext (coeff_incl aTilde)

private theorem solution_ofReal (t : ℝ) :
    (solution t : ℂ) = Fourier.realization (coeff aTilde) t :=
  Fourier.ofReal_realRealization ((conjReflL_eq_self_iff_coeff _ aTilde).1 aTilde_spec.2.2.1) t

/-- The forcing realizes `cos t`. -/
private theorem realRealization_forcing (t : ℝ) :
    Fourier.realRealization (coeff (cosineForcing 1 : X₂ ℂ ν₆₅)) t = Real.cos t := by
  rw [Fourier.realRealization, realization_cosineForcing, Complex.ofReal_one, one_mul,
    Complex.ofReal_re]

/-- **The equation on `ℝ`** by the polynomial system transfer at `L = 1`. -/
private theorem solution_ode (t : ℝ) :
    deriv (deriv solution) t + 1 / 10 * deriv solution t + 4 * solution t - solution t ^ 3 =
      Real.cos t := by
  obtain ⟨_, _, hEq⟩ := Fourier.SystemTransfer.system_transfer_real (L := 1) !![4] !![1 / 10] 1
    (by simp) (fun _ => (CompPoly.X 0 : CompPoly 1) ^ 3) (a := fun _ => coeff aTilde)
    (g := fun _ => coeff (cosineForcing 1 : X₂ ℂ ν₆₅)) (fun _ => summable_coeff aTilde)
    (fun _ => summable_coeff _)
    (fun _ => (conjReflL_eq_self_iff_coeff _ aTilde).1 aTilde_spec.2.2.1) fun l n => by
      obtain rfl := Subsingleton.elim l 0
      refine Eq.trans ?_ (aTilde_spec.2.1 n)
      rw [Fin.sum_univ_one, Fourier.SystemTransfer.symbol2_apply, rawF,
        multiConvCoeff_eq_rawEval_X_pow (summable_coeff aTilde) 3 n]
      congr 3
      simp [duffing]
      ring
  have e := hEq 0 t
  rw [Fin.sum_univ_one, realRealization_forcing] at e
  change _ - solution t * solution t * solution t - _ = 0 at e
  simp at e
  unfold solution at *
  linear_combination e

/-- **THE ANALYTIC ENDPOINT** (the cubic Duffing equation at `c = (1/10, 4, 1)`): the certified
zero `aTilde` of the raw Fourier map, with the ball statement of `duffing_cubic_l2_existsUnique`,
is conjugate-symmetric and realizes the real-analytic `2π`-periodic solution `u = solution` of
`u'' + u'/10 + 4u − u³ = cos t` on `ℝ`, the sum of its Fourier series `∑ ãₙ e^{int}` at every
`t`, with the holomorphic extension `extension` on the strip `|Im z| < log (6/5)`. -/
theorem duffing_cubic_analytic_solution :
    aTilde ∈ Metric.closedBall abar (1 / 250000) ∧
      (∀ n, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) aTilde n = 0) ∧
      conjRefl aTilde = aTilde ∧
      (∀ z ∈ Metric.closedBall abar (1 / 250000),
        (∀ n, rawF 3 (duffing (1 / 10) 4) (cosineForcing 1) z n = 0) → z = aTilde) ∧
      (∀ t : ℝ, HasSum (fun n : ℤ => coeff aTilde n * Complex.exp (n * t * Complex.I))
        (solution t)) ∧
      AnalyticOnNhd ℝ solution Set.univ ∧
      Function.Periodic solution (2 * Real.pi) ∧
      AnalyticOnNhd ℂ extension {z : ℂ | |z.im| < Real.log (6 / 5)} ∧
      (∀ t : ℝ, extension t = solution t) ∧
      ∀ t : ℝ, deriv (deriv solution) t + 1 / 10 * deriv solution t + 4 * solution t -
        solution t ^ 3 = Real.cos t := by
  obtain ⟨hball, hzero, hreal, huniq⟩ := aTilde_spec
  refine ⟨hball, hzero, hreal, huniq, fun t => ?_, ?_, Fourier.realRealization_periodic _, ?_,
    fun t => (Fourier.complexRealization_ofReal _ t).trans (solution_ofReal t).symm,
    solution_ode⟩
  · rw [solution_ofReal]
    exact Fourier.hasSum_realization (summable_coeff aTilde) t
  · have h := Fourier.analyticOnNhd_realRealization (incl aTilde) one_lt_ν₆₅
    rw [coeff_incl_aTilde] at h
    exact h
  · have h := Fourier.analyticOnNhd_complexRealization (incl aTilde)
    rw [coeff_incl_aTilde] at h
    exact h

end FourierDuffing.Cubic.Certificate

end
