import RadiiPolynomial.Applications.Fourier.PolynomialSystem

/-!
# Forced Gray–Scott equations: Fourier data

The original species satisfy `u'' − uv² + (1−u) / 12 + ε cos x = 0` and
`v'' + uv² − v / 8 = 0`. Both coefficient sequences lie in unweighted complex
`ℓ¹(ℤ)`, and their product has the maximum norm. The constant centre is `(1 / 4, 1 / 2)`.
The certificate uses the same ball of radius `1 / 100` for every `|ε| ≤ 1 / 400`.
-/

open scoped ENNReal NNReal DiscreteConvolution
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge

noncomputable section

namespace FourierGrayScott

/-- The unit amplitude weight on the full Fourier index. -/
def oneW (_ : ℤ) : ℝ := 1

/-- The unit weight is strictly positive. -/
instance : PosWeight oneW := ⟨fun _ => zero_lt_one⟩

/-- Complex scalar fibres with unit weight. -/
abbrev E := WeightedScalar ℂ oneW

/-- The species space `ℓ¹(ℤ;ℂ)`. -/
abbrev X := WeightedLp ℤ E 1

/-- Two species with the maximum of their sequence norms. -/
abbrev V := Fin 2 → X

/-- The single zero-mode head. -/
abbrev head : Finset ℤ := {0}

/-- The physical validation radius. -/
def radius : ℝ := 1 / 100

/-- The first linear diffusion–reaction symbol. -/
def σa (n : ℤ) : ℂ := (n : ℂ) ^ 2 + 1 / 12

/-- The second linear diffusion–reaction symbol. -/
def σb (n : ℤ) : ℂ := (n : ℂ) ^ 2 + 1 / 8

/-- The original, unsummed diagonal linear symbol. -/
def μ (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ := !![-σa n, 0; 0, -σb n]

/-- The reaction cubic `uv²`. -/
def q : CompPoly 2 := .mul (.mul (.X 0) (.X 1)) (.X 1)

/-- The original polynomial tuple; rawF subtracts this tuple. -/
def f : Fin 2 → CompPoly 2 := ![q, .neg q]

/-- The Fourier coefficients of the signed forcing `ε cos x`. -/
def cosForce (ε : ℝ) : X := single 1 ((ε / 2 : ℝ) : ℂ) + single (-1) ((ε / 2 : ℝ) : ℂ)

/-- The negative feed and cosine, matching the subtraction convention of rawF. -/
def g (ε : ℝ) : V := ![-(single 0 (1 / 12 : ℂ) + cosForce ε), 0]

/-- The homogeneous steady centre. -/
def xBar : V := ![single 0 (1 / 4 : ℂ), single 0 (1 / 2 : ℂ)]

/-- The original, unsummed Fourier coefficient equations. -/
abbrev raw (ε : ℝ) (a : V) := RadiiPolynomial.Fourier.PolynomialSystem.rawF μ f (g ε) a

end FourierGrayScott
