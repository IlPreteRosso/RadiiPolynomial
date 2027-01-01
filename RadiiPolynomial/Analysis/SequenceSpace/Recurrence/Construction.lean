import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Algebra
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Parity
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Comparison

/-!
# Two sufficient tests for the same coefficient product

The first uses the two parity subsequences. The second compares monic
columns with a positive solution through each degree. Both construct
the product through the same absolute bound.
-/

noncomputable section
namespace RadiiPolynomial.Recurrence.Model

variable {w : ℕ → ℝ} [PosWeight w]

/-- The backward coefficients may decrease between consecutive indices.
They need only increase weakly along each parity subsequence. -/
def ofParity (c : ℕ → ℝ) (h0 : c 0 = 0) (hp : ∀ n, 0 ≤ c n)
    (hh : ∀ n, c n ≤ 1/2) (step : ∀ n, c n ≤ c (n+2))
    (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i*w j) : Model c w :=
  ofNonnegative c h0 (fun i => by linarith [hh i])
    (Linearization.nonneg_of_parity c h0 hh hp step) hw hm

/-- Positive finite comparisons allow backward coefficients above one half.
Bounded evaluation on an interval requires its own argument. -/
def ofComparison (c : ℕ → ℝ) (h0 : c 0 = 0) (hp : ∀ i, 0 < c (i+1))
    (hlt : ∀ i, c i < 1) (h : Comparison.Admits c)
    (hw : Monotone w) (hm : ∀ i j, w (i+j) ≤ w i*w j) : Model c w :=
  ofNonnegative c h0 (fun i => (sub_pos.mpr (hlt i)).ne')
    (Comparison.nonnegative c h0 hlt hp h) hw hm

end RadiiPolynomial.Recurrence.Model
