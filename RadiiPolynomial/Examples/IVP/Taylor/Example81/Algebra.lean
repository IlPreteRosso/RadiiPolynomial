import RadiiPolynomial.Applications.IVP.Taylor.Polynomial
import RadiiPolynomial.Examples.IVP.Taylor.Example81.Numbers

/-!
# Example 8.1: equation and finite numerical input

The polynomial system is interpreted as a Taylor coefficient field.
Its finite comparison matrix comes from the same syntax and centre.
-/

open scoped BigOperators Topology
open Metric Set Filter ContinuousLinearMap RadiiPolynomial


namespace Example81

/-! ## 1. Parameters -/

abbrev N : ℕ := 10
abbrev L : ℕ := 1
/-- Scoped: `L` is a reducible abbreviation of the numeral, so a global instance would also
serve every `NeZero 1` query outside this example. -/
scoped instance : NeZero L := ⟨by decide⟩
abbrev ν_q : ℚ := 1
noncomputable def ν_val : PosReal := ⟨1, by norm_num⟩

lemma ν_val_eq_q : (ν_val : ℝ) = ((ν_q : ℚ) : ℝ) := by
  show ν_val.1 = _; simp [ν_val, ν_q]

/-! ## 3. Vector field f -/

def x₀_q : Fin L → ℚ := fun _ => 1 / 2

noncomputable def x₀ (l : Fin L) : ℝ := (x₀_q l : ℝ)

open MvPolyBridge (CompPoly) in
def f_cpoly : Fin L → CompPoly L
  | _ => .X 0 * .X 0 - .X 0


noncomputable def f (a : Fin L → l1Weighted ν_val) (l : Fin L) : l1Weighted ν_val :=
  (f_cpoly l).evalBanach a

/-- Executable inputs for the certificate. -/
def numerics : IVP.HeadData L N :=
  IVP.HeadData.forTaylor N f_cpoly (IVP.HeadData.taylorInverseColumns N f_cpoly (fun _ => abar_0))
    (fun _ => abar_0) ν_q (fun _ => by simp [abar_0])

noncomputable def data : IVP.TaylorData ν_val L N :=
  numerics.taylor ν_val ν_val_eq_q

/-! ## 6. The coefficient operator `F` -/

/-- The sequence-space operator `F`, generated from the vector field `f`
via the IVP Taylor recurrence `IVP.ivpCoeffs`:
  `F(a)_l(0) = a_l(0) − x₀(l)`,
  `F(a)_l(n+1) = (n+1)·a_l(n+1) − f(a)_l(n)`.
Codomain is the raw coefficient sequence `SystemCoeff L = Fin L → ℕ → ℝ`. -/
noncomputable def F (a : XL1 ν_val L) : SystemCoeff L :=
  fun l n => IVP.ivpCoeffs f x₀ a l n

end Example81
