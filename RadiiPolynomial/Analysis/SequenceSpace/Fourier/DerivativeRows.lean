import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization
import RadiiPolynomial.Analysis.Norm.InfiniteSum

/-!
# Fourier differentiation from the nonzero modes

A periodic derivative has zero constant mode. When a coefficient equation
determines only its nonzero modes, subtract the forcing mean before realization.
-/

namespace RadiiPolynomial.Fourier

/-- Nonzero derivative rows give the derivative after removing the real part of
the forcing mean. No moment of the unknown is required in advance. -/
theorem hasDerivAt_realRealization_of_nonzero_modes {a b : ℤ → ℂ}
    (hb : Summable fun n => ‖b n‖)
    (rows : ∀ n, n ≠ 0 → derivCoeff a n = b n) (t : ℝ) :
    HasDerivAt (realRealization a) (realRealization b t - (b 0).re) t := by
  have eq : derivCoeff a = b - Pi.single 0 (b 0) := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [derivCoeff]
    rw [rows n hn, Pi.sub_apply, Pi.single_eq_of_ne hn, sub_zero]
  have hs := NormHelpers.summable_norm_sub hb (summable_norm_single 0 (b 0))
  rw [← eq] at hs
  have hd := hasDerivAt_realRealization hs t
  rw [eq] at hd
  simpa [realRealization, realization_sub hb (summable_norm_single 0 (b 0)),
    realization_single] using hd

end RadiiPolynomial.Fourier
