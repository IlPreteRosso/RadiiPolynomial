import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HighHead
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ArchivedWeight

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem high_defect_paired_read_of_weighted_read (w : WaveCase)
    (hRead : ∀ i j : ℕ, represent (archiveW w) (D w (pairedMode j)) (i:ℤ) =
      (boundaryValue w i j:ℂ))
    (j : Fin (w.data.order+1)) (i : ℕ) (hi : w.data.order < i) :
    waveDefect w (pairedMode j.val) (i:ℤ) = -(boundaryValue w i j.val:ℂ) := by
  have hj : j.val≤w.data.order := Nat.le_of_lt_succ j.isLt
  change pairedMode j.val (i:ℤ) -
    seriesB (caseMatrix w) (fun i => (wCaseFn w i:ℝ)) (D w (pairedMode j.val)) (i:ℤ)=_
  have hi' : ¬ (i:ℤ).natAbs ≤ w.data.order := by
    simpa only [Int.natAbs_natCast] using Nat.not_le_of_gt hi
  rw [pairedMode_coeff, Int.natAbs_natCast, ite_eq_right (by omega), seriesB_coeff,
    dite_eq_right hi', zero_sub, ← multSeries_coeff, ← archivedWeight_representation,
    hRead i j.val]

theorem qp_bound_of_weighted_read (w : WaveCase)
    (hRead : ∀ i j : ℕ, represent (archiveW w) (D w (pairedMode j)) (i:ℤ) =
      (boundaryValue w i j:ℂ))
    (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x) :
    ‖highCut w.data.order (waveDefect w (lowCut w.data.order x))‖ ≤
      (qpCap w : ℝ)*‖lowCut w.data.order x‖ :=
  qp_bound_of_entries w (high_defect_paired_read_of_weighted_read w hRead) x he hr

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
