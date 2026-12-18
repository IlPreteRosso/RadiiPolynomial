import RadiiPolynomial.Certification.Fourier.System.Data

/-!
# Forced Gray–Scott equations: the problem and its rational record

The original species satisfy `u'' − uv² + (1−u) / 12 + ε cos x = 0` and
`v'' + uv² − v / 8 = 0`. Both coefficient sequences lie in unweighted complex
`ℓ¹(ℤ)`, and their product has the maximum norm. The constant centre is `(1 / 4, 1 / 2)`.
The certificate uses the same ball of radius `1 / 100` for every `|ε| ≤ 1 / 400`.

This file holds the problem (`μ`, `f`, `g`, `xBar`, `radius`, `raw`) and the record `leaf` of
`Certification/Fourier/System/Data.lean`: the term `uv²` with the rows `(1, −1)`, the row mix
`(3R₀ + 4R₁, R₁)`, the zero-mode head and the budgets of the radius `1 / 100`.
-/

open scoped ENNReal NNReal DiscreteConvolution
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier (cosineForcing)
open RadiiPolynomial.Certification.Fourier.System
  (SystemFourierLeafQ headTableOfArray windowInvOfArray)

noncomputable section

namespace FourierGrayScott

/-- The unit amplitude weight on the full Fourier index. -/
abbrev oneW : ℤ → ℝ := unitWeight

/-- Complex scalar fibres with unit weight. -/
abbrev E := WeightedScalar ℂ oneW

/-- The species space `ℓ¹(ℤ;ℂ)`. -/
abbrev X := WeightedLp ℤ E 1

/-- Two species with the maximum of their sequence norms. -/
abbrev V := Fin 2 → X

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

/-- The negative feed and cosine, matching the subtraction convention of rawF. -/
def g (ε : ℝ) : V := ![-(single 0 (1 / 12 : ℂ) + cosineForcing ε), 0]

/-- The homogeneous steady centre. -/
def xBar : V := ![single 0 (1 / 4 : ℂ), single 0 (1 / 2 : ℂ)]

/-- The original, unsummed Fourier coefficient equations. -/
abbrev raw (ε : ℝ) (a : V) := RadiiPolynomial.Fourier.PolynomialSystem.rawF μ f (g ε) a

/-- **The rational record of the problem**: symbol `diag(−1/12, −1/8) − n²`, the term `uv²` with
rows `(1, −1)`, the row mix `(3R₀ + 4R₁, R₁)`, forcing `−1/12 δ₀ + ε (−½ δ₁ − ½ δ₋₁)` with
`|ε| ≤ 1/400`, the centre `(¼ δ₀, ½ δ₀)`, the zero-mode head with its inverse `(2, 4; −4, 0)`, the
window inverses at `n = ±1`, and the budgets and constants of the radius `1/100`. -/
def leaf : SystemFourierLeafQ 2 1 where
  head := some 0
  second := ![true, true]
  c₀ := !![-1 / 12, 0; 0, -1 / 8]
  c₁ := 0
  c₂ := 1
  terms := ![q]
  rows := !![1; -1]
  S := !![3, 4; 0, 1]
  Sinv := !![1 / 3, -4 / 3; 0, 1]
  g₀ := ![⟨[(0, ⟨-1 / 12, 0⟩)]⟩, 0]
  g₁ := ![⟨[(1, ⟨-1 / 2, 0⟩), (-1, ⟨-1 / 2, 0⟩)]⟩, 0]
  epsBar := 1 / 400
  centre := ![⟨[(0, ⟨1 / 4, 0⟩)]⟩, ⟨[(0, ⟨1 / 2, 0⟩)]⟩]
  Mh := headTableOfArray 0 #[#[(2, 0), (4, 0)], #[(-4, 0), (0, 0)]]
  N₁ := 2
  Dinv := windowInvOfArray 2
    #[#[#[(-4 / 13, 0), (16 / 13, 0)], #[(0, 0), (-8 / 9, 0)]], #[],
      #[#[(-4 / 13, 0), (16 / 13, 0)], #[(0, 0), (-8 / 9, 0)]]]
  Pinv := !![1 / 3, -4 / 3; 0, 1]
  x := ![5 / 48, 1 / 32]
  θ := 5 / 48
  w := 0
  wRes := 1
  bZ₀ := fun _ _ => 0
  bZ₁ := ![![3 / 13, 3 / 13], ![2 / 9, 2 / 9]]
  bΛ := ![![2, 4], ![4, 8 / 9]]
  β := ![1 / 4, 1 / 2]
  Y₀ := 3 / 1300
  Z₀ := 0
  Z₁ := 6 / 13
  Z₂ := 759 / 50
  Λ := 6
  Nvar := 253 / 10000
  r₀ := 1 / 100

end FourierGrayScott
