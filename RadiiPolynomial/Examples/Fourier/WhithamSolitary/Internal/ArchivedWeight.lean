import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualOps

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open scoped BigOperators

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

theorem archivedWeight_representation (w : WaveCase) :
    represent (archiveW w) =
      multSeries (Finset.Icc (-(w.data.order:ℤ)) w.data.order)
        (signedWeight (fun i => (wCaseFn w i:ℝ))) := by
  rw [archiveW,storedKernel,represent_kernel]
  congr 1
  funext k
  simp only [pow_zero,one_mul,signedWeight]
  by_cases hk : k.natAbs ≤ w.data.order
  · rw [dite_eq_left hk]
    have h := congrArg (fun q : ℚ => (q:ℂ)) (weight_exact w ⟨k.natAbs,by omega⟩)
    push_cast at h
    have he : rawMode w.data.order (weightData w) k =
        rawMode w.data.order (weightData w) (k.natAbs:ℤ) := by
      unfold rawMode
      simp only [Int.natAbs_natCast]
    rwa [he,Int.natCast_natAbs,Complex.ofReal_ratCast]
  · simp [rawMode,hk]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
