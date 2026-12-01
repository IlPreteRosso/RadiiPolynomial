import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowSoundness
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadBudget

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary
noncomputable section

theorem finiteDefect_from_checked_rows (w : WaveCase)
    (h : ∀ i : Fin (w.data.order+1), rowCheck (prepared w) i.val = true) :
    finiteDefect (caseModel w) w.data (caseMatrix w) ≤
      1/(100*(rowAccuracy w:ℝ)) := by
  have hacc : (0:ℝ) < rowAccuracy w := by cases w <;> norm_num [rowAccuracy]
  have hn : (0:ℝ) < (w.data.order:ℝ)+1 := by positivity
  let r : ℝ := 1/(200*((rowAccuracy w*(w.data.order+1):Nat):ℝ))
  have hrow (i j : Fin (w.data.order+1)) :
      |rawResidual (caseModel w) w.data (caseMatrix w) i j| ≤ r :=
    rowCheck_sound_strong w i (h i) j
  have hr : 0 ≤ r := by dsimp [r]; positivity
  apply (finite_defect_from_raw _ _ _ r hr hrow).trans_eq
  dsimp [r]
  push_cast
  field_simp [hacc.ne',hn.ne']
  ring

end
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
