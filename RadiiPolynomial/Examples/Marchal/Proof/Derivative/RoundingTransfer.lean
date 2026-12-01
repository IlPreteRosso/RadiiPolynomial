import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! Entrywise nearest-grid rounding for the finite signed defect. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

def roundGrid (grid den : ℕ) (z : ℤ) : ℤ :=
  (2*(grid:ℤ)*z+(den:ℤ))/(2*(den:ℤ))

theorem oneAxis_roundGrid (grid den : ℕ) (hg : 0 < grid) (hd : 0 < den) (z : ℤ) :
    |(z:ℝ)/(den:ℝ) - (roundGrid grid den z:ℝ)/(grid:ℝ)| ≤ 1/(2*(grid:ℝ)) := by
  let q := roundGrid grid den z
  have H : (0:ℤ) < 2*(den:ℤ) := by positivity
  have h₀ : q * (2*(den:ℤ)) ≤ 2*(grid:ℤ)*z+(den:ℤ) :=
    Int.ediv_mul_le _ H.ne'
  have h₁ : 2*(grid:ℤ)*z+(den:ℤ) < (q+1)*(2*(den:ℤ)) :=
    Int.lt_ediv_add_one_mul_self _ H
  have l : (q:ℝ) * (2*(den:ℝ)) ≤ 2*(grid:ℝ)*z+(den:ℝ) := by exact_mod_cast h₀
  have u : 2*(grid:ℝ)*z+(den:ℝ) < ((q:ℝ)+1)*(2*(den:ℝ)) := by exact_mod_cast h₁
  have hq : |2*(grid:ℝ)*(z:ℝ)-2*(den:ℝ)*(q:ℝ)| ≤ (den:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  have hd' : (0:ℝ) < (den:ℝ) := by exact_mod_cast hd
  have hg' : (0:ℝ) < (grid:ℝ) := by exact_mod_cast hg
  have he : (z:ℝ)/(den:ℝ) - (q:ℝ)/(grid:ℝ) =
      (2*(grid:ℝ)*(z:ℝ)-2*(den:ℝ)*(q:ℝ))/(2*(den:ℝ)*(grid:ℝ)) := by
    field_simp [hd'.ne',hg'.ne']
  change |(z:ℝ)/(den:ℝ) - (q:ℝ)/(grid:ℝ)| ≤ _
  have hdenom : (0:ℝ) < 2*(den:ℝ)*(grid:ℝ) := by positivity
  rw [he,abs_div,abs_of_pos hdenom]
  calc
    _ ≤ (den:ℝ)/(2*(den:ℝ)*(grid:ℝ)) := div_le_div_of_nonneg_right hq (by positivity)
    _ = _ := by field_simp [hd'.ne',hg'.ne']

end RadiiPolynomial.Examples.Marchal.Internal.Validation
