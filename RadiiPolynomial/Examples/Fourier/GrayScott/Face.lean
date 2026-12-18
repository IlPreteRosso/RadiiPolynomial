import RadiiPolynomial.Examples.Fourier.GrayScott.Certificate
import RadiiPolynomial.Certification.Fourier.System.Certify

/-!
# Forced Gray–Scott: one unique zero of the original Fourier equations

The record's end theorem `SystemFourierLeafQ.existsUnique` at `leaf` gives one zero of the
record's original equations in its ball, for every `|ε| ≤ 1 / 400`. The bindings below identify
the record's centre, radius, parameter range, symbol, rows and forcing with the problem's own,
which returns the zero to the original unsummed Gray–Scott equations.
-/

open scoped ENNReal NNReal DiscreteConvolution
open Metric RadiiPolynomial RadiiPolynomial.WeightedLp MvPolyBridge
open RadiiPolynomial.Fourier
open RadiiPolynomial.Certification.Fourier.System (SystemFourierLeafQ)

noncomputable section

namespace FourierGrayScott.Face

/-- The record's centre is the homogeneous centre. -/
theorem xBar_eq : leaf.xBar = xBar := by
  funext i
  refine ext_coeff (funext fun n => ?_)
  rw [SystemFourierLeafQ.coeff_xBar]
  fin_cases i <;> simp [leaf, xBar, coeff_single, Pi.single_apply]

/-- The record's radius is the physical radius. -/
theorem radius_eq : ((leaf.r₀ : ℚ) : ℝ) = radius := by
  norm_num [leaf, radius]

/-- The amplitude range `|ε| ≤ 1/400` is the record's range. -/
theorem eps_le {ε : ℝ} (he : |ε| ≤ 1 / 400) : |ε| ≤ (leaf.epsBar : ℝ) := by
  norm_num [leaf]
  exact he

/-- The record's symbol is the original diagonal symbol. -/
theorem μ_eq : leaf.μ = μ := by
  funext n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SystemFourierLeafQ.μ_apply, μ, σa, σb, leaf] <;> ring

/-- The record's generated rows evaluate as the original polynomial tuple. -/
theorem rawEval_f (c : Fin 2 → ℤ → ℂ) (i : Fin 2) (n : ℤ) :
    PolynomialFace.rawEval (leaf.f i) c n = PolynomialFace.rawEval (f i) c n := by
  rw [SystemFourierLeafQ.rawEval_f]
  fin_cases i <;> simp [leaf, f, PolynomialFace.rawEval]

/-- The record's forcing has the coefficients of the feed and the signed cosine. -/
theorem coeff_g (ε : ℝ) (i : Fin 2) (n : ℤ) : coeff (leaf.g ε i) n = coeff (g ε i) n := by
  rw [SystemFourierLeafQ.coeff_g]
  fin_cases i
  · by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> by_cases h2 : n = -1 <;>
      simp [leaf, g, coeff_single, cosCoeff, h0, h1, h2] <;> first | omega | ring
  · simp [leaf, g]

/-- The record's original equations are the original Gray–Scott equations. -/
theorem rawF_eq (ε : ℝ) (a : V) :
    PolynomialSystem.rawF leaf.μ leaf.f (leaf.g ε) a = raw ε a :=
  congrFun (PolynomialSystem.rawF_congr μ_eq (fun l c n => rawEval_f c l n) (coeff_g ε)) a

/-- For the chosen uniform amplitude range `|ε| ≤ 1/400`, the original unsummed Fourier
equations have exactly one coefficient zero in the closed ball of radius `1/100` about
`(¼ δ₀, ½ δ₀)`, for the maximum over the two species of the unweighted complex `ℓ¹` norms.
Uniqueness is among all complex coefficient zeros in this ball. The proof is the record's
`existsUnique` at `leaf`, read through the bindings above. -/
theorem existsUnique_original (ε : ℝ) (he : |ε| ≤ 1 / 400) :
    ∃! a ∈ closedBall xBar radius, raw ε a = 0 := by
  have h := leaf.existsUnique Certificate.checks Certificate.chunkChecks ε (eps_le he)
  rw [xBar_eq, radius_eq] at h
  simpa only [rawF_eq] using h

end FourierGrayScott.Face
