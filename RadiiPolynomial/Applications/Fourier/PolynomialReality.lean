import RadiiPolynomial.Algebra.Polynomial.CompPoly.Convolution
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Operators.RealityConvolution

/-!
# Conjugate reflection of raw polynomial evaluations

Conjugating coefficients and reversing their indices commutes with `PolynomialFace.rawEval`.
This identity is used both for Fourier systems and for polynomial rates.
-/

open MvPolyBridge

namespace RadiiPolynomial.Fourier

namespace PolynomialFace

/-- Evaluating a rational polynomial on reflected-conjugate families gives the
reflected conjugate of its evaluation on the original families. -/
theorem rawEval_conjRefl {M : Type*} [AddCommGroup M] [DecidableEq M] {L : ℕ}
    (P : CompPoly L) (c c' : Fin L → M → ℂ)
    (hc : ∀ i n, c' i n = starRingEnd ℂ (c i (-n))) (n : M) :
    rawEval P c' n = starRingEnd ℂ (rawEval P c (-n)) := by
  induction P generalizing n with
  | C r =>
      by_cases hn : n = 0
      · subst n; simp [rawEval]
      · simp [rawEval, hn]
  | X i => exact hc i n
  | add P Q ihP ihQ => simp [rawEval, ihP, ihQ]
  | sub P Q ihP ihQ => simp [rawEval, ihP, ihQ]
  | neg P ih => simp [rawEval, ih]
  | smul r P ih => simp [rawEval, ih]
  | mul P Q ihP ihQ =>
      rw [rawEval, rawEval,
        show rawEval P c' = _ from funext ihP,
        show rawEval Q c' = _ from funext ihQ]
      exact (RadiiPolynomial.DiscreteConvolution.conj_addRingConvolution_neg _ _ n).symm

end PolynomialFace

end RadiiPolynomial.Fourier
