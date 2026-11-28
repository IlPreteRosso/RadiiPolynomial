import RadiiPolynomial.Examples.Fourier.ConvectiveCahnHilliard.Certificate
import RadiiPolynomial.Examples.Fourier.ConvectiveCahnHilliard.Regularity
import RadiiPolynomial.Applications.Fourier.PolynomialReality

/-!
# A classical forced convective Cahn–Hilliard steady state

The certified physical coefficient zero is unique among all complex ℓ¹ states
in the whole closed radius-1/8 ball about zero. The mean constraint is part of
the equations. Conjugate reflection gives a real Fourier profile; the model's
chemical-potential bootstrap gives four classical derivatives.
-/

open scoped ENNReal NNReal DiscreteConvolution ComplexConjugate
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.Fourier MvPolyBridge

noncomputable section
namespace RadiiPolynomial.Examples.ConvectiveCahnHilliard

private abbrev reflected (a : X) : X :=
  WeightedLp.conjReflL (w := unitW) (fun _ => rfl) a

private theorem reflect_square (a : X) (n : ℤ) :
    square (reflected a) n = conj (square a (-n)) := by
  simpa only [PolynomialFace.rawEval, square] using
    PolynomialFace.rawEval_conjRefl (.mul (.X 0) (.X 0) : CompPoly 1)
      (fun _ => coeff a) (fun _ => coeff (reflected a))
      (fun _ k => WeightedLp.coeff_conjReflL (w := unitW) (fun _ => rfl) a k) n

private theorem reflect_cube (a : X) (n : ℤ) :
    cube (reflected a) n = conj (cube a (-n)) := by
  simpa only [PolynomialFace.rawEval, square, cube] using
    PolynomialFace.rawEval_conjRefl (.mul (.mul (.X 0) (.X 0)) (.X 0) : CompPoly 1)
      (fun _ => coeff a) (fun _ => coeff (reflected a))
      (fun _ k => WeightedLp.coeff_conjReflL (w := unitW) (fun _ => rfl) a k) n

private theorem reflect_equation {D ε : ℝ} {a : X} (h : CoeffEq D ε a) :
    CoeffEq D ε (reflected a) := by
  constructor
  · rw [show coeff (reflected a) 0 = conj (coeff a (-0)) from
      WeightedLp.coeff_conjReflL (w := unitW) (fun _ => rfl) a 0]
    simp [h.1]
  intro n hn
  have he := congrArg (starRingEnd ℂ) (h.2 (-n) (neg_ne_zero.mpr hn))
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_intCast, map_ofNat, map_zero,
    Int.cast_neg, map_neg, Complex.conj_I, Complex.conj_ofReal] at he
  rw [reflect_square, reflect_cube, show coeff (reflected a) n = conj (coeff a (-n)) from
    WeightedLp.coeff_conjReflL (w := unitW) (fun _ => rfl) a n]
  have hc : conj (cosCoeff (-n)) = cosCoeff n := by
    by_cases hp : n = 1 <;> by_cases hm : n = -1 <;>
      simp [cosCoeff, hp, hm, neg_eq_iff_eq_neg, map_ofNat]
  rw [hc] at he
  linear_combination he

/-- Uniqueness in the physical coefficient ball forces conjugate symmetry. -/
theorem symmetric_of_unique {D ε : ℝ} {a : X} (ha : ‖a‖ ≤ 1 / 8)
    (h : CoeffEq D ε a) (hu : ∀ b : X, ‖b‖ ≤ 1 / 8 → CoeffEq D ε b → b = a) :
    ∀ n : ℤ, coeff a (-n) = conj (coeff a n) := by
  apply (WeightedLp.conjReflL_eq_self_iff_coeff (w := unitW) (fun _ => rfl) a).mp
  exact hu (reflected a) ((WeightedLp.norm_conjReflL (w := unitW) (fun _ => rfl) a).le.trans ha)
    (reflect_equation h)

/-- A unique original coefficient zero realizes the full physical endpoint. -/
theorem physical_of_coefficient (D ε : ℝ) (h : CoefficientCertificate D ε) : Certified D ε := by
  obtain ⟨a, ⟨ha, hz⟩, huniq⟩ := h
  have ha' : ‖a‖ ≤ (1 / 8 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using ha
  have hu (b : X) (hb : ‖b‖ ≤ 1 / 8) (eq : CoeffEq D ε b) : b = a :=
    huniq b ⟨by simpa only [mem_closedBall, dist_zero_right] using hb, eq⟩
  have hs := symmetric_of_unique ha' hz hu
  obtain ⟨hc, hsteady⟩ := classical_of_coeff D ε a hz.2 hs
  refine ⟨a, ha', hz, hu, ?_, realRealization_periodic _, ?_,
    hc, hsteady⟩
  · intro t
    rw [profile, ofReal_realRealization hs]
    exact hasSum_realization (summable_coeff a) t
  · simpa only [profile, hz.1, Complex.zero_re, mul_zero] using
      integral_realRealization (summable_coeff a)

/-- For every real |D|≤1 and |ε|≤1/32, the direct one-state certificate supplies
exactly the original mean-zero, 2π-periodic C⁴ physical steady profile recorded
by `Certified`. Uniqueness is of the coefficient sequence among all complex ℓ¹ states
in the closed radius-1/8 ball; no uniqueness of functions is claimed. -/
theorem main_theorem (D ε : ℝ) (hD : |D| ≤ 1) (hε : |ε| ≤ 1 / 32) : Certified D ε :=
  physical_of_coefficient D ε (direct_coefficient D ε hD hε)

end RadiiPolynomial.Examples.ConvectiveCahnHilliard
