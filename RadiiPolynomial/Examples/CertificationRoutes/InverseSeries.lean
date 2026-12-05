import RadiiPolynomial.Certification.PowerSeries.PolynomialZero

/-! # Inverting the series equation `x + x² = t`

The stored proposal has centre `t` and a two-column return block.
`exact_costs` and `first_selected` check the radius schedule by kernel
reduction. The first accepted radius is `1/50` in the weighted coefficient
norm with geometric weight `(1/10)^n`. The weight and the radius serve
different purposes.

`certified_branch` gives the unique coefficient solution in the closed
ball. The same series satisfies the scalar equation and the error bound
on the entire interval `|t| ≤ 1/10`.
-/

open RadiiPolynomial MvPolyBridge

namespace RadiiPolynomial.Examples.CertificationRoutes.InverseSeries

def equation : SeriesPolynomial where
  polynomial := .add (.X 0) (.mul (.X 0) (.X 0))
  forcingCoeffs := #[0, 1]

def proposal : SeriesNewton where
  N := 1
  centerCoeffs := #[0, 1]
  inverseCols j := if j = 0 then #[1, -2] else #[0, 1]

def test : SeriesPolynomialTest := ⟨equation, proposal, 1 / 10⟩

def radii : List ℚ := [1 / 200, 1 / 50, 1 / 25]

theorem rejects_small : ¬test.Accepts (1 / 200) := by decide +kernel

theorem accepts_mid : test.Accepts (1 / 50) := by decide +kernel

theorem first_selected :
    (firstAcceptedRadius test.Accepts radii).map Subtype.val = some (1 / 50) := by
  decide +kernel

theorem exact_costs :
    radii.map (fun r => let b := test.boundsAt r
      (b.Y₀, b.Z₀, b.Z₁, b.Z₂, b.margin r)) =
      [(1 / 100, 0, 1 / 5, 12 / 5, 303 / 50000),
       (1 / 100, 0, 1 / 5, 12 / 5, -63 / 12500),
       (1 / 100, 0, 1 / 5, 12 / 5, -227 / 12500)] := by
  decide +kernel

noncomputable def weight : PosReal := test.weight accepts_mid.1

abbrev Coefficients := l1Weighted weight

theorem weight_value : (weight : ℝ) = 1 / 10 := by
  change ((1 / 10 : ℚ) : ℝ) = 1 / 10
  norm_num

theorem norm_coefficients (x : Coefficients) :
    ‖x‖ = ∑' n : ℕ, |x.toSeq n| * (1 / 10 : ℝ) ^ n := by
  rw [l1Weighted.norm_eq_tsum, weight_value]

noncomputable def timeSeries : Coefficients := proposal.center weight

noncomputable def coefficientRoot : Coefficients := test.root accepts_mid

theorem coefficient_exists_unique :
    ∃! x : Coefficients, ‖x - timeSeries‖ ≤ (1 / 50 : ℝ) ∧ x + x * x = timeSeries := by
  have h := test.existsUnique accepts_mid
  simp only [Metric.mem_closedBall, dist_eq_norm] at h
  change ∃! x : Coefficients, ‖x - timeSeries‖ ≤ ((1 / 50 : ℚ) : ℝ) ∧
    (x + x * x) - timeSeries = 0 at h
  simpa [sub_eq_zero] using h

theorem coefficient_root :
    ‖coefficientRoot - timeSeries‖ ≤ (1 / 50 : ℝ) ∧
      coefficientRoot + coefficientRoot * coefficientRoot = timeSeries := by
  have h := test.root_spec accepts_mid
  simp only [Metric.mem_closedBall, dist_eq_norm] at h
  change ‖coefficientRoot - timeSeries‖ ≤ ((1 / 50 : ℚ) : ℝ) ∧
    (coefficientRoot + coefficientRoot * coefficientRoot) - timeSeries = 0 at h
  simpa [sub_eq_zero] using h

theorem timeSeries_eval (t : ℝ) : timeSeries.eval t = t := by
  change (l1Weighted.ofRatArray (ν := weight) #[0, 1]).eval t = t
  rw [l1Weighted.eval_ofRatArray]
  norm_num [Finset.sum_range_succ]

theorem physical_root {t : ℝ} (ht : |t| ≤ 1 / 10) :
    coefficientRoot.eval t + coefficientRoot.eval t * coefficientRoot.eval t = t ∧
      |coefficientRoot.eval t - t| ≤ 1 / 50 := by
  have hdom : |t| ≤ (weight : ℝ) := by rwa [weight_value]
  have h := test.observe accepts_mid hdom
  change coefficientRoot.eval t + coefficientRoot.eval t * coefficientRoot.eval t =
    timeSeries.eval t ∧ |coefficientRoot.eval t - timeSeries.eval t| ≤ ((1 / 50 : ℚ) : ℝ) at h
  simpa [timeSeries_eval] using h

theorem certified_branch :
    ∃ x : Coefficients,
      ‖x - timeSeries‖ ≤ (1 / 50 : ℝ) ∧ x + x * x = timeSeries ∧
        (∀ y : Coefficients, ‖y - timeSeries‖ ≤ (1 / 50 : ℝ) →
          y + y * y = timeSeries → y = x) ∧
        (∀ t : ℝ, |t| ≤ 1 / 10 →
          x.eval t + x.eval t * x.eval t = t ∧ |x.eval t - t| ≤ 1 / 50) := by
  refine ⟨coefficientRoot, coefficient_root.1, coefficient_root.2, ?_, ?_⟩
  · intro y hy heq
    exact coefficient_exists_unique.unique ⟨hy, heq⟩ coefficient_root
  · intro t ht
    exact physical_root ht

end RadiiPolynomial.Examples.CertificationRoutes.InverseSeries
