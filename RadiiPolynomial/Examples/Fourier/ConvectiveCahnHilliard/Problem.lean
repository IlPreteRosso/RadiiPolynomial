import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-!
# A forced convective Cahn–Hilliard steady state

Zaks, Podolny, Nepomnyashchy and Golovin study the equation
`u_t + D u u_x + (u − u³ + u_xx)_xx = 0` in *SIAM Journal on Applied Mathematics*
66 (2005), 700–720, following Golovin, Davis and Nepomnyashchy, *Physica D* 122
(1998), 202–230. This example certifies a variant of that model: the steady equation has an added
forcing `ε cos x`, and the coefficient of `u_xx` in the chemical potential is `1/2`.
The prescribed mean is zero.
-/
open scoped ENNReal NNReal DiscreteConvolution
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp
open RadiiPolynomial.Fourier

noncomputable section
namespace RadiiPolynomial.Examples.ConvectiveCahnHilliard

def unitW (_ : ℤ) : ℝ := 1
instance : PosWeight unitW := ⟨fun _ => zero_lt_one⟩
abbrev E := WeightedScalar ℂ unitW
abbrev X := WeightedLp ℤ E 1
abbrev V := Fin 1 → X

def square (a : X) : ℤ → ℂ := coeff a ⋆ᵣ₊ coeff a
def cube (a : X) : ℤ → ℂ := square a ⋆ᵣ₊ coeff a
def profile (a : X) : ℝ → ℝ := realRealization (coeff a)

/-- The zero mode is prescribed separately. All other modes satisfy the original equation. -/
def CoeffEq (D ε : ℝ) (a : X) : Prop :=
  coeff a 0 = 0 ∧ ∀ n : ℤ, n ≠ 0 →
    ((n : ℂ) ^ 2 - (n : ℂ) ^ 4 / 2) * coeff a n -
      (Complex.I * (D : ℂ) * n / 2) * square a n - (n : ℂ) ^ 2 * cube a n +
      (ε : ℂ) * cosCoeff n = 0

/-- Uniqueness of the Fourier coefficient sequence among all complex ℓ¹ states in the
closed radius-1/8 ball about zero. The mean constraint is part of `CoeffEq`. -/
def CoefficientCertificate (D ε : ℝ) : Prop :=
  ∃! a ∈ closedBall (0 : X) (1 / 8), CoeffEq D ε a

/-- Pointwise original differential equation, with both derivatives of the chemical potential. -/
def Steady (D ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, deriv (deriv (fun y => (u y) ^ 3 - u y - (1 / 2 : ℝ) * deriv (deriv u) y)) x -
    D * u x * deriv u x + ε * Real.cos x = 0

/-- The unique coefficient sequence in the whole radius-1/8 ball realizes a real,
mean-zero, periodic classical solution. No uniqueness of functions is asserted. -/
def Certified (D ε : ℝ) : Prop :=
  ∃ a : X, ‖a‖ ≤ 1 / 8 ∧ CoeffEq D ε a ∧
    (∀ b : X, ‖b‖ ≤ 1 / 8 → CoeffEq D ε b → b = a) ∧
    (∀ x : ℝ, HasSum (fun n : ℤ => coeff a n * Complex.exp (n * x * Complex.I))
      ((profile a x : ℝ) : ℂ)) ∧
    Function.Periodic (profile a) (2 * Real.pi) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), profile a x) = 0 ∧
    ContDiff ℝ 4 (profile a) ∧ Steady D ε (profile a)

end RadiiPolynomial.Examples.ConvectiveCahnHilliard
end
