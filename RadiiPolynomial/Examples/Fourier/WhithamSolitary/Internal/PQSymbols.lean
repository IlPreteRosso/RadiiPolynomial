import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SymbolBounds

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

open LeanCert.Core RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem tailLift_eq_liftMode (w : WaveCase) (j : ℕ) :
    cellLiftSymbol (caseModel w) w.data.halfWidth j = liftMode w.data j := by
  cases w
  · change 1 + (4 / Real.pi^2) * cellFrequency (50 : ℝ) j ^ 2 = liftMode gravity j
    have hT : gravity.surfaceTension = 0 := rfl
    rw [liftMode, ite_eq_left hT]
    change 1 + (4 / Real.pi^2) * ((j : ℝ) * Real.pi / 50)^2 = 1 + 4*((j : ℝ)/50)^2
    field_simp [Real.pi_ne_zero]
  · change 1 + 3 * cellFrequency (100 : ℝ) j ^ 2 = liftMode capillary j
    rw [liftMode, ite_eq_right (by decide : capillary.surfaceTension ≠ 0)]
    change 1 + 3 * cellFrequency (100 : ℝ) j ^ 2 =
      1 + (↑(3 : ℚ) : ℝ) * cellFrequency (100 : ℝ) j ^ 2
    norm_num

private theorem case_tailTension (w : WaveCase) :
    (caseModel w).surfaceTension = (w.data.surfaceTension : ℝ) := by
  cases w
  · change (0 : ℝ) = (↑(0 : ℚ) : ℝ)
    norm_num
  · change (3 : ℝ) = (↑(3 : ℚ) : ℝ)
    norm_num

private theorem case_tailSpeed (w : WaveCase) :
    (caseModel w).speed = (w.data.speed : ℝ) := by
  cases w
  · change (11/10 : ℝ) = (↑(11/10 : ℚ) : ℝ)
    norm_num
  · change (4/5 : ℝ) = (↑(4/5 : ℚ) : ℝ)
    norm_num

private def tailBox (p : WaveData) (j : ℕ) : IntervalDyadic :=
  mulBox ((dispersionBox p.surfaceTension p.halfWidth j).sub (point p.speed)) (liftModeBox p j)

/-- The adjacent tail table starts at mode N+1 and ends at mode 2N. -/
def symbolTail (w : WaveCase) : Array GridBox :=
  Array.ofFn fun s : Fin w.data.order =>
    GridBox.ofDyadic (tailBox w.data (w.data.order+1+s.val))

private def tailDomainAndSignCheck (w : WaveCase) : Bool :=
  let boxes := symbolTail w
  (List.finRange w.data.order).all fun s =>
    let j := w.data.order+1+s.val
    let freq := freqBox w.data.halfWidth j
    let b := boxes[s.val]!
    decide (0 < freq.lo.toRat ∧ 0 < (tanhDenominator freq).lo.toRat ∧
      (w = .gravityCase → b.hi < 0) ∧ (w = .capillaryCase → 0 < b.lo))

private theorem tailDomainAndSignCheck_pass (w : WaveCase) :
    tailDomainAndSignCheck w = true := by
  cases w <;> native_decide

private theorem tailDomainAndSign (w : WaveCase) (s : Fin w.data.order) :
    let freq := freqBox w.data.halfWidth (w.data.order+1+s.val)
    let b := (symbolTail w)[s.val]!
    0 < freq.lo.toRat ∧ 0 < (tanhDenominator freq).lo.toRat ∧
      (w = .gravityCase → b.hi < 0) ∧ (w = .capillaryCase → 0 < b.lo) :=
  of_decide_eq_true (List.all_eq_true.mp (tailDomainAndSignCheck_pass w) s (by simp))

theorem symbolTail_sound (w : WaveCase) (s : Fin w.data.order) :
    ((symbolTail w)[s.val]!).encloses
      (cellLinearSymbol (caseModel w) w.data.halfWidth (w.data.order+1+s.val)) := by
  let j := w.data.order+1+s.val
  have hb : (symbolTail w)[s.val]! = GridBox.ofDyadic (tailBox w.data j) := by
    simp [symbolTail, j, s.isLt]
  rw [hb]
  apply GridBox.encloses_ofDyadic
  rw [cellLinearSymbol, tailLift_eq_liftMode, case_tailTension, case_tailSpeed]
  have hWidth : 0 < w.data.halfWidth := by cases w <;> decide
  have h := tailDomainAndSign w s
  exact mem_mulBox (IntervalDyadic.mem_sub
    (mem_dispersionBox _ hWidth (fun _ => h.1) (fun _ => h.2.1)) (mem_point _))
    (mem_liftModeBox _ _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
