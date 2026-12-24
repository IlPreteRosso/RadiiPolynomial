import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.FiniteRow
import RadiiPolynomial.Certification.IVP.Chebyshev
import RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.Numbers

/-!
# The Blasius approximation of Costin and Tanveer: the finite checks

The state is `u = (F, F', F'')` in the time `t ∈ [-1, 1]`, `x = 5/4 (t + 1)`. The equation is
`u' = 5/4 (u₁, u₂, -u₀ u₂)` with `u(-1) = (0, 0, 1)`. The space is the product of three weighted
`ℓ¹` Chebyshev algebras of weight `13/10`. The comparison columns are computed from the field and
the centre, and the return matrix is the rounded inverse that the library proposes for them.

* `checks`: the bounds of the radii polynomial at the centre, tails included. One finite
  proposition on the generated matrix, by compiled evaluation.
* `cert`: one zero of the returned map in the ball of radius `r₀ = 15/10^7` about the centre.
* `centre_check`: the centre against the printed polynomial and its two derivatives, in the kernel.
-/

open MvPolyBridge ChebyshevIVP

namespace RadiiPolynomial.Examples.IVP.Chebyshev.Blasius

/-! ## The problem in the coefficient space -/

/-- The degree of the centre. -/
abbrev N : ℕ := 20

/-- The rescaled field `5/4 (u₁, u₂, -u₀ u₂)`. -/
def field : Fin 3 → CompPoly 3 :=
  ![.smul (5 / 4) (.X 1), .smul (5 / 4) (.X 2), .smul (-5 / 4) (.mul (.X 0) (.X 2))]

/-- The initial value `(F, F', F'')(0)` ((5), page 2 of the paper). -/
def initial : Fin 3 → ℚ := ![0, 0, 1]

private def row (a : Array ℤ) : Array ℚ := a.map fun z : ℤ => (z : ℚ) / 2 ^ 60

/-! One constant for each component, so that the compiled check computes each row once. -/

private def centre₀ : Array ℚ := row centreNum₀
private def centre₁ : Array ℚ := row centreNum₁
private def centre₂ : Array ℚ := row centreNum₂

/-- The centre: three rows of 21 undoubled Chebyshev coefficients. -/
def centre : Fin 3 → Array ℚ := ![centre₀, centre₁, centre₂]

/-- The comparison columns of the field at the centre. -/
private def comparison : Array (Array ℚ) :=
  Array.ofFn fun j : Fin (3 * (N + 1)) =>
    let (m, mn) := finProdFinEquiv.symm j
    (List.finRange 3).foldl (fun r l => r ++ comparisonColumns N field centre l m mn) #[]

private def roundEntry (D : ℕ) (x : ℚ) : ℚ := (((D : ℚ) * x + 1 / 2).floor : ℚ) / D

/-- The return matrix, proposed by the library from the comparison columns and rounded to
denominator `2 ^ 30`. -/
private def packed : Array (Array ℚ) :=
  (proposeInverse N (columnsOfArray (L := 3) N comparison) (roundEntry (2 ^ 30))).getD #[]

/-- The finite input of the certificate, at the weight `13/10`. -/
def head : IVP.HeadData 3 N where
  A_col := columnsOfArray N packed
  DF_col := columnsOfArray N comparison
  abar_Q := centre
  ν_q := 13 / 10
  habar_size l := by fin_cases l <;> exact Array.size_map.trans (by decide)

/-! ## The certificate of the solution -/

/-- The bounds and the radius of the radii polynomial. -/
def budget : ChebCertQ 3 where
  Y₀ := 2 / 10 ^ 7
  Z₀ := 1 / 1000
  Z₁ := 8465 / 10000
  Z₂ := 45
  r₀ := 15 / 10 ^ 7
  R := ![331 / 100, 244 / 100, 161 / 100]
  K := 123 / 10
  ε := 85 / 1000
  C := 9 / 2
  B := 10

/-- The leakage caps of the nine blocks. -/
def leakage : Fin 3 → Fin 3 → ℚ :=
  ![![10 / 1000, 38 / 1000, 17 / 1000], ![12 / 1000, 10 / 1000, 36 / 1000],
    ![30 / 1000, 8 / 1000, 47 / 1000]]

/-- All finite checks of the certificate. -/
theorem checks : budget.ChecksK .exactCols (10 ^ 12) leakage head field initial := by
  change head.ChecksZ₀ExactCols (10 ^ 12) budget.Z₀ ∧ _
  native_decide

/-- The weight `13/10`. -/
noncomputable def ν : PosReal := ⟨13 / 10, by norm_num⟩

instance factOneLeWeight : Fact (1 ≤ (ν : ℝ)) := ⟨by change (1 : ℝ) ≤ 13 / 10; norm_num⟩

/-- The finite input at the real weight. -/
noncomputable def data : ChebyshevData ν 3 N :=
  ofHeadData head ν (by change (13 / 10 : ℝ) = ((13 / 10 : ℚ) : ℝ); norm_num)

/-- One zero of the returned map in the ball of radius `r₀` about the centre, and the finite defect
below one. -/
theorem cert :
    (∃! a ∈ Metric.closedBall data.abar (budget.r₀ : ℝ),
      data.G (banachField field) (fun l => (initial l : ℝ)) a = 0) ∧
      finiteBlockMatrixNorm ν data.defect.finBlock < 1 :=
  data.certifyK field initial budget leakage .exactCols (10 ^ 12) checks

/-! ## The centre and the printed polynomial -/

/-- The printed polynomial `F0` ((7), (8) and (11), pages 2 and 3) as syntax, with `P` in Horner
form. -/
def F0Poly : CompPoly 1 :=
  .add (.smul (1 / 2) (.mul (.X 0) (.X 0))) (.mul (.mul (.mul (.X 0) (.X 0)) (.mul (.X 0) (.X 0)))
    ((List.finRange 13).foldr (fun (j : Fin 13) acc => .add
      (.C (2 / (5 * (((j : ℕ) : ℚ) + 2) * (((j : ℕ) : ℚ) + 3) * (((j : ℕ) : ℚ) + 4)) *
        p j * (2 / 5) ^ (j : ℕ))) (.mul (.X 0) acc)) (.C 0)))

/-- `F0` and its first two formal derivatives. -/
def F0Jet : Fin 3 → CompPoly 1 := ![F0Poly, F0Poly.pderiv 0, (F0Poly.pderiv 0).pderiv 0]

/-- The row of `x = 5/4 + 5/4 t`, with the undoubled coefficient `5/8` of `t`. -/
def timeRow (k : ℕ) : ℚ := if k = 0 then 5 / 4 else 5 / 8

/-- The mass of the centre minus the printed polynomial, for `F`, `F'` and `F''`. -/
theorem centre_check : ∀ i, (chebRow (fun k => (centre i).getD k 0) N -
    (F0Jet i).evalWith FinCoeff.ops fun _ => chebRow timeRow 1).mass (fun _ => 1) ≤
      3 / 10 ^ 7 := by
  decide +kernel

end RadiiPolynomial.Examples.IVP.Chebyshev.Blasius
