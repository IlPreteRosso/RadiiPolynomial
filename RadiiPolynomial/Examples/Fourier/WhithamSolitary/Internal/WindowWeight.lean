import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.L2Multiplier

noncomputable section
open MeasureTheory Set Complex Filter
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

variable (d : ℝ)

def windowWeight (v : ℝ → ℂ) : ℝ → ℂ := (Ioo (-d) d).indicator v

theorem windowWeight_measurable {v : ℝ → ℂ} (hv : Measurable v) :
    Measurable (windowWeight d v) := hv.indicator measurableSet_Ioo

theorem windowWeight_norm_le {v : ℝ → ℂ} {V : ℝ} (hV₀ : 0 ≤ V)
    (hV : ∀ x, ‖v x‖ ≤ V) (x : ℝ) :
    ‖windowWeight d v x‖ ≤ V := by
  by_cases h : x ∈ Ioo (-d) d
  · simpa [windowWeight,h] using hV x
  · simpa [windowWeight,h] using hV₀

def windowMult (v : ℝ → ℂ) (hv : Measurable v) (V : ℝ)
    (hV₀ : 0 ≤ V) (hV : ∀ x, ‖v x‖ ≤ V) : ComplexL2 →L[ℂ] ComplexL2 :=
  mulOperator (windowWeight d v) (windowWeight_measurable d hv) V hV₀ (windowWeight_norm_le d hV₀ hV)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
