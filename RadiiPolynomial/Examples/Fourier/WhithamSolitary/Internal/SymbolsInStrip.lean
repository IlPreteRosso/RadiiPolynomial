import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolAnalytic

noncomputable section
open Complex

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private def complexLift (ν : ℝ) (z : ℂ) : ℂ := 1 + (ν : ℂ)*z^2

private theorem complexLift_ne_zero {ν a : ℝ} (hν : 0 ≤ ν) (hνa : ν*a^2 < 1)
    {z : ℂ} (hz : |z.im| ≤ a) : complexLift ν z ≠ 0 := by
  have hy : z.im^2 ≤ a^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg z.im) hz 2
    rwa [sq_abs] at h
  have h₀ : 0 < 1 + ν*(z.re*z.re-z.im*z.im) := by
    have h₁ : ν*z.im^2 < 1 := (mul_le_mul_of_nonneg_left hy hν).trans_lt hνa
    have h₂ : 0 ≤ ν*z.re^2 := by positivity
    linarith only [h₁, h₂, show 1+ν*(z.re*z.re-z.im*z.im) = 1+ν*z.re^2-ν*z.im^2 by ring]
  have h : 0 < (complexLift ν z).re := by
    simpa only [complexLift, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, zero_mul, pow_two] using h₀
  intro he
  rw [he, Complex.zero_re] at h
  exact (lt_irrefl 0) h

/-- Residual localization symbol in angular frequency \(q=2\pi\xi\). -/
def residualStripSymbol (m : GraphModel) (z : ℂ) : ℂ :=
  dispersionRoot m.surfaceTension z / complexLift m.lift z

def zerothStripSymbol (m : GraphModel) (z : ℂ) : ℂ :=
  ((dispersionRoot m.surfaceTension z - (m.speed : ℂ))*complexLift m.lift z)⁻¹

def firstStripSymbol (m : GraphModel) (z : ℂ) : ℂ :=
  (Complex.I*z)*zerothStripSymbol m z

/-- The third localization symbol with the gravity constant split off.
The omitted gravity term \(-1/c\) acts by local scalar multiplication. -/
def secondStripSymbol (m : GraphModel) (z : ℂ) : ℂ :=
  (dispersionRoot m.surfaceTension z - (m.speed : ℂ))⁻¹ +
    if m.surfaceTension = 0 then (m.speed : ℂ)⁻¹ else 0

theorem residualStripSymbol_analytic (m : GraphModel) {a : ℝ}
    (hT : 0 ≤ m.surfaceTension) (ha : a < Real.pi/2)
    (hT' : 2*m.surfaceTension*a^2 < 1)
    (hν : 0 ≤ m.lift) (hν' : m.lift*a^2 < 1)
    {z : ℂ} (hz : |z.im| ≤ a) : AnalyticAt ℂ (residualStripSymbol m) z := by
  exact (dispersionRoot_analytic hT ha hT' hz).div
    (by unfold complexLift; fun_prop) (complexLift_ne_zero hν hν' hz)

theorem localizationSymbols_analytic (m : GraphModel) {a : ℝ}
    (hT : 0 ≤ m.surfaceTension) (ha : a < Real.pi/2)
    (hT' : 2*m.surfaceTension*a^2 < 1)
    (hν : 0 ≤ m.lift) (hν' : m.lift*a^2 < 1)
    {z : ℂ} (hz : |z.im| ≤ a)
    (hgap : dispersionRoot m.surfaceTension z ≠ (m.speed : ℂ)) :
    AnalyticAt ℂ (zerothStripSymbol m) z ∧ AnalyticAt ℂ (firstStripSymbol m) z ∧
      AnalyticAt ℂ (secondStripSymbol m) z := by
  have hA : AnalyticAt ℂ (fun w => dispersionRoot m.surfaceTension w - (m.speed : ℂ)) z :=
    (dispersionRoot_analytic hT ha hT' hz).sub analyticAt_const
  have hl : AnalyticAt ℂ (complexLift m.lift) z := by unfold complexLift; fun_prop
  have hq : AnalyticAt ℂ (zerothStripSymbol m) z := (hA.mul hl).inv
    (mul_ne_zero (sub_ne_zero.2 hgap) (complexLift_ne_zero hν hν' hz))
  exact ⟨hq, (by fun_prop : AnalyticAt ℂ (fun w => Complex.I*w) z).mul hq,
    ((hA.inv (sub_ne_zero.2 hgap)).add analyticAt_const)⟩

theorem gravity_residualStripSymbol_analytic {z : ℂ} (hz : |z.im| ≤ (1/2 : ℝ)) :
    AnalyticAt ℂ (residualStripSymbol gravityModel) z := by
  apply residualStripSymbol_analytic gravityModel (by norm_num [gravityModel])
    (by linarith [Real.pi_gt_three]) (by norm_num [gravityModel])
    (by change 0 ≤ 4/Real.pi^2; positivity) _ hz
  change 4/Real.pi^2*(1/2)^2 < 1
  have hp : 0 < Real.pi^2 := by positivity
  field_simp
  nlinarith [Real.pi_gt_three]

theorem capillary_residualStripSymbol_analytic {z : ℂ} (hz : |z.im| ≤ (1/4 : ℝ)) :
    AnalyticAt ℂ (residualStripSymbol capillaryModel) z :=
  residualStripSymbol_analytic capillaryModel (by norm_num [capillaryModel])
    (by linarith [Real.pi_gt_three]) (by norm_num [capillaryModel])
    (by norm_num [capillaryModel]) (by norm_num [capillaryModel]) hz

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
