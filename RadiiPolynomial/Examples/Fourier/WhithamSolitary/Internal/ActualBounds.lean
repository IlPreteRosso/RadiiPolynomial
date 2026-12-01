import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.AllRows
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteFromRows

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary
noncomputable section

theorem gravity_finite_defect : finiteDefect gravityModel gravity gravityMatrix ≤ (1/100 : ℝ) := by
  have h := finiteDefect_from_checked_rows .gravityCase (all_row_checks .gravityCase)
  change finiteDefect gravityModel gravity gravityMatrix ≤ 1/(100*(rowAccuracy .gravityCase:ℝ)) at h
  simpa only [rowAccuracy,Nat.cast_one,mul_one] using h

theorem capillary_finite_defect_strong :
    finiteDefect capillaryModel capillary capillaryMatrix ≤ (1/1000 : ℝ) := by
  have h := finiteDefect_from_checked_rows .capillaryCase (all_row_checks .capillaryCase)
  change finiteDefect capillaryModel capillary capillaryMatrix ≤ 1/(100*(10:ℝ)) at h
  exact h.trans (by norm_num)

theorem actual_products_checked (w : WaveCase) (i : Fin (w.data.order+1)) :
    let d := prepared w
    let r := products d i.val
    checkedRow r.a0 d.even r.c0 packDepth packBits = true ∧
      checkedRow r.a2 d.even r.c2 packDepth packBits = true := by
  have h := checked_parts (prepared w) i.val (all_row_checks w i)
  exact ⟨h.1,h.2.1⟩

end
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
