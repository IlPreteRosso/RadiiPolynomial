import RadiiPolynomial.Certification.PowerSeries.PolynomialZero

/-!
# Test (family PS): generality witness for the polynomial-zero face, degree 3

Not part of the default build (imported by no module); build it with
`lake build RadiiPolynomial.Examples.tests.PS.Cubic`.

`x·x·x - x = 6 + t` on `ℓ¹_ν`, `ν = 1`, `N = 10`: the exact root of `a₀³ - a₀ = 6` is `a₀ = 2`
with `P′(a₀) = 11`. The approximate zero `x̄`, the lower-triangular approximate inverse (the
Cauchy matrix of the rationalised Taylor coefficients `bQ` of `1/P′(x̄)`) and the bounds are exact
rationals; the rational checks validate them, and `SeriesPolynomialTest.existsUnique` gives a unique
power-series zero within `10⁻⁶` of `x̄`.
-/

open RadiiPolynomial MvPolyBridge

namespace Tests.PS

/-- Rationalised Taylor coefficients of `1/P′(x̄)`: the columns of the approximate inverse. -/
def bQ : Array ℚ := #[909090909090909/10000000000000000, -90157776108189/10000000000000000,
  11362860211983/10000000000000000, -384868588673/2500000000000000,
  108049470721/5000000000000000, -484128461/156250000000000, 2252942923/5000000000000000,
  -330980211/5000000000000000, 9799619/1000000000000000, -7297193/5000000000000000,
  2183999/10000000000000000]

def equation : SeriesPolynomial :=
  ⟨.sub (.mul (.mul (.X 0) (.X 0)) (.X 0)) (.X 0), #[6,1]⟩

def proposal : SeriesNewton where
  N := 10
  centerCoeffs := #[2, 909090909090909/10000000000000000, -9015777610819/2000000000000000,
    3787620070661/10000000000000000, -384868588673/10000000000000000,
    84413649/19531250000000, -5164036917/10000000000000000, 321848989/5000000000000000,
    -82745053/10000000000000000, 5444233/5000000000000000, -1459439/10000000000000000]
  inverseCols := fun j => Array.ofFn fun i : Fin 11 =>
    if (j : ℕ) ≤ i then bQ.getD ((i : ℕ) - j) 0 else 0

def cub : SeriesPolynomialTest := ⟨equation, proposal, 1⟩

def originalCaps : NewtonBoundsQ :=
  ⟨2069/100000000000000, 3083/1000000000000000000, 1021/10000, 637/500⟩

theorem cub_checks : cub.Accepts (1/1000000) :=
  cub.accepts_of_bounds (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (cap := originalCaps) (by decide +kernel) (by decide +kernel) (by decide +kernel)

noncomputable def ν₁ : PosReal := cub.weight cub_checks.1
noncomputable def candidate : l1Weighted ν₁ := proposal.center ν₁
noncomputable def forcing : l1Weighted ν₁ := equation.forcing ν₁

theorem candidate_coeff (n : ℕ) : l1Weighted.toSeq candidate n = (cub.a n : ℝ) :=
  l1Weighted.toSeq_ofRatArray _ _
theorem forcing_coeff (n : ℕ) : l1Weighted.toSeq forcing n = (cub.cq n : ℝ) :=
  l1Weighted.toSeq_ofRatArray _ _

theorem cub_existsUnique :
    ∃! x ∈ Metric.closedBall candidate ((1/1000000 : ℚ) : ℝ),
      x * x * x - x - forcing = 0 := cub.existsUnique cub_checks

end Tests.PS
