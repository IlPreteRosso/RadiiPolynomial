import RadiiPolynomial.Certification.IVP.Chebyshev.Generated

/-!
# The computed Chebyshev certificate: acceptance, the generated comparison and refusals

The problem is `u' = (u² - u) / 8`, `u(-1) = 1/2`, with three modes at weight `3/2`. The centre has
two coefficients, so the head pads it with one zero. Every check is `decide +kernel`.

* `accepted`, `certified`: the computed record is accepted, and `checksK_ofHead` gives the zero in
  its ball. The hypotheses of the soundness theorem are therefore satisfiable.
* `head_comparison`: the stored comparison is the exact finite Jacobian at the centre.
* `not_accepts_of_radius_zero`, `not_accepts_of_residual_zero`, `exact_centre_refused`: a record
  with radius zero is refused. This is the case of a centre that solves the problem exactly.
* `wrong_initial_value_refused`: the same centre with another initial value is refused.
* `long_row_refused`: a centre row with more than three coefficients is refused at the call.

The module is imported by nothing.
-/

open RadiiPolynomial ChebyshevIVP MvPolyBridge RadiiPolynomial.Certification.Rational

namespace Tests.CH.Generated

/-- The field `u ↦ (u² - u) / 8`. -/
def field : Fin 1 → CompPoly 1 := fun _ => .smul (1 / 8) (.X 0 * .X 0 - .X 0)

def initial : Fin 1 → ℚ := fun _ => 1 / 2

def centre : Fin 1 → Array ℚ := fun _ => #[15 / 32, -1 / 64]

def head : IVP.HeadData 1 2 := .forChebyshev 2 field centre (3 / 2)

/-- The record of a head for the initial value `p`. -/
def recordOf (q : IVP.HeadData 1 2) (p : Fin 1 → ℚ) : ChebCertQ 1 :=
  .ofHead q field p (defectCap (defectGrid 2 q.ν_q) q)

/-! ## An accepted record and its conclusion -/

theorem accepted : (recordOf head initial).Accepts := by decide +kernel

noncomputable section

def ν : PosReal := ⟨3 / 2, by norm_num⟩

local instance : Fact (1 ≤ (ν : ℝ)) := ⟨by change (1 : ℝ) ≤ 3 / 2; norm_num⟩

def data : ChebyshevData ν 1 2 :=
  ofHeadData head ν (by change (3 / 2 : ℝ) = ((3 / 2 : ℚ) : ℝ); norm_num)

theorem certified :
    (∃! a ∈ Metric.closedBall data.abar ((recordOf head initial).r₀ : ℝ),
      data.G (banachField field) (fun l => (initial l : ℝ)) a = 0) ∧
      finiteBlockMatrixNorm ν data.defect.finBlock < 1 :=
  have hν := data.toAtWeight.ν_q_pos
  data.certifyK field initial (recordOf head initial) _ .exactCols _
    (checksK_ofHead head field initial hν
      (checksZ₀By_defectCap (defectGrid_pos hν) head hν.le) accepted)

end

/-! ## The generated comparison -/

/-- The comparison columns of the generated head are the exact finite Jacobian at the centre. -/
theorem head_comparison (n m : Fin 3) :
    (head.DF_col 0 0 m).getD n 0 = compPolyDFQ field centre 0 0 n m := by
  have h : ∀ m : Fin 3, head.DF_col 0 0 m =
      Cached.comparisonColumns (Cached.rows field centre) 2 0 0 m := by decide +kernel
  rw [h, Cached.comparisonColumns_eq, comparisonColumns_getD]

/-! ## Refusals -/

/-- No record with radius zero is accepted. -/
theorem not_accepts_of_radius_zero {L : ℕ} {C : ChebCertQ L} (h : C.r₀ = 0) : ¬C.Accepts :=
  fun ha => ha.1.ne' h

/-- For every head, a computed residual bound equal to zero gives radius zero and no acceptance. -/
theorem not_accepts_of_residual_zero {L N : ℕ} [NeZero L] (q : IVP.HeadData L N)
    (f : Fin L → CompPoly L) (p : Fin L → ℚ) (Z₀ : ℚ) (h : (ChebCertQ.ofHead q f p Z₀).Y₀ = 0) :
    ¬(ChebCertQ.ofHead q f p Z₀).Accepts :=
  not_accepts_of_radius_zero (by
    change 2 * (ChebCertQ.ofHead q f p Z₀).Y₀ / _ = 0
    rw [h, mul_zero, zero_div])

/-- The constant solution `u = 1` as a centre: the residual and the radius are zero. -/
theorem exact_centre_refused :
    let C := recordOf (.forChebyshev 2 field (fun _ => #[1]) (3 / 2)) fun _ => 1
    C.Y₀ = 0 ∧ C.r₀ = 0 ∧ ¬C.Accepts := by decide +kernel

/-- The accepted centre does not serve the initial value `5`. -/
theorem wrong_initial_value_refused : ¬(recordOf head fun _ => 5).Accepts := by decide +kernel

/-- A row with four coefficients. -/
def long : Fin 1 → Array ℚ := fun _ => #[15 / 32, -1 / 64, 0, 1 / 1000]

/-- The length condition of the head is false for `long` at three modes, so no head exists there. -/
theorem long_row_refused : ¬∀ l, (long l).size ≤ 2 + 1 := by decide +kernel

/--
error: could not synthesize default value for parameter 'hfit' using tactics
---
error: Tactic `decide` proved that the proposition
  ∀ (l : Fin 1), (long l).size ≤ 2 + 1
is false
-/
#guard_msgs in
example : IVP.HeadData 1 2 := .forChebyshev 2 field long (3 / 2)

/-- With four modes the same row is taken. -/
example : IVP.HeadData 1 3 := .forChebyshev 3 field long (3 / 2)

end Tests.CH.Generated
