import RadiiPolynomial.Certification.IVP.Taylor
import RadiiPolynomial.Examples.IVP.Taylor.Example83.Numbers

/-!
# Example 8.3: equation and finite numerical input

The polynomial system is interpreted as a Taylor coefficient field.
The archived comparison matrix is checked against that field at the centre.
-/

open scoped BigOperators Topology
open Metric Set Filter ContinuousLinearMap RadiiPolynomial


namespace Example83

/-! ## 1. Parameters -/

abbrev N : ℕ := 30
abbrev L : ℕ := 3
/-- Scoped: `L` is a reducible abbreviation of the numeral, so a global instance would also
serve every `NeZero 3` query outside this example. -/
scoped instance : NeZero L := ⟨by decide⟩
abbrev ν_q : ℚ := 3 / 20
noncomputable def ν_val : PosReal := ⟨3/20, by norm_num⟩

lemma ν_val_eq_q : (ν_val : ℝ) = ((ν_q : ℚ) : ℝ) := by
  show ν_val.1 = _; simp [ν_val, ν_q]


/-- Centre arrays supplied in increasing degree order. -/
def abar_Q : Fin L → Array ℚ
  | 0 => abar_0
  | 1 => abar_1
  | 2 => abar_2

/-! ## 3. Lorenz vector field f -/

abbrev σ_q : ℚ := 10
abbrev ρ_q_val : ℚ := 28
abbrev β_q : ℚ := 8 / 3

def x₀_q : Fin L → ℚ := ![(1 : ℚ), 0, 0]

noncomputable def x₀ (l : Fin L) : ℝ := (x₀_q l : ℝ)

open MvPolyBridge (CompPoly) in
def f_cpoly : Fin L → CompPoly L
  | 0 => .smul σ_q (.X 1 - .X 0)
  | 1 => .smul ρ_q_val (.X 0) - .X 1 - .X 0 * .X 2
  | 2 => -(.smul β_q (.X 2)) + .X 0 * .X 1

noncomputable def f (a : Fin L → l1Weighted ν_val) (l : Fin L) : l1Weighted ν_val :=
  (f_cpoly l).evalBanach a

/-- Executable inputs for the certificate. -/
def numerics : IVP.HeadData L N where
  A_col := A_col
  DF_col := DF_col
  abar_Q := abar_Q
  ν_q := ν_q
  habar_size := fun l => by fin_cases l <;> simp [abar_Q, abar_0, abar_1, abar_2]

noncomputable def data : IVP.TaylorData ν_val L N :=
  numerics.taylor ν_val ν_val_eq_q

/-- The sequence-space operator `F`, generated from the vector field `f` via
the IVP Taylor recurrence `IVP.ivpCoeffs`:
  `F(a)_l(0) = a_l(0) − x₀(l)`,
  `F(a)_l(n+1) = (n+1)·a_l(n+1) − f(a)_l(n)`.
Codomain is the raw coefficient sequence `SystemCoeff L = Fin L → ℕ → ℝ`. -/
noncomputable def F (a : XL1 ν_val L) : SystemCoeff L :=
  fun l n => IVP.ivpCoeffs f x₀ a l n

/-- Bound each centre component by the exact weighted rational sum. -/
lemma abar_norm_le (l : Fin L) : ‖data.abar l‖ ≤ ((![20, 26, 11] : Fin L → ℚ) l : ℝ) := by
  rw [data.norm_abar_eq]
  have h : ∀ i, IVP.abarNormQ N numerics.abar_Q ν_q i ≤ (![20, 26, 11] : Fin L → ℚ) i := by
    decide +kernel
  exact Rat.cast_le.mpr (h l)

lemma abar_norm_0_le : ‖data.abar 0‖ ≤ (20 : ℝ) := by simpa using abar_norm_le 0
lemma abar_norm_1_le : ‖data.abar 1‖ ≤ (26 : ℝ) := by simpa using abar_norm_le 1
lemma abar_norm_2_le : ‖data.abar 2‖ ≤ (11 : ℝ) := by simpa using abar_norm_le 2

end Example83
