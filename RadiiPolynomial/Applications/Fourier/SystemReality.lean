import RadiiPolynomial.Applications.Fourier.PolynomialSystem
import RadiiPolynomial.Applications.Fourier.PolynomialReality

/-!
# Conjugate symmetry of polynomial coefficient equations

For a matrix symbol and forcing fixed by conjugate reflection, reflecting the
unknowns reflects their raw residual. A zero that is unique in a closed ball
about a conjugate-symmetric centre therefore has conjugate-symmetric coefficients.
The covariance of the polynomial is an identity of raw coefficient families.
-/

open scoped ENNReal DiscreteConvolution
open Metric MvPolyBridge

namespace RadiiPolynomial.Fourier

open WeightedLp

namespace PolynomialSystem

/-- For a conjugate-symmetric symbol and forcing, any tuple with reflected-conjugate
coefficients has the reflected-conjugate raw residual. -/
theorem rawF_conjRefl {M : Type*} [AddCommGroup M] [DecidableEq M] {E : M → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)] [FiberTrivialization ℂ M E]
    {p : ℝ≥0∞} {L : ℕ}
    (μ : M → Matrix (Fin L) (Fin L) ℂ) (f : Fin L → CompPoly L)
    (g a a' : Fin L → WeightedLp M E p)
    (hμ : ∀ n i j, μ (-n) i j = starRingEnd ℂ (μ n i j))
    (hg : ∀ i n, coeff (g i) (-n) = starRingEnd ℂ (coeff (g i) n))
    (ha : ∀ i n, coeff (a' i) n = starRingEnd ℂ (coeff (a i) (-n)))
    (l : Fin L) (n : M) :
    rawF μ f g a' l n = starRingEnd ℂ (rawF μ f g a l (-n)) := by
  simp only [rawF, map_sub, map_sum, map_mul]
  rw [PolynomialFace.rawEval_conjRefl (f l) _ _ ha n,
    show coeff (g l) n = _ by simpa only [neg_neg] using hg l (-n)]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show μ n l j = _ by simpa only [neg_neg] using hμ (-n) l j, ha j n]

/-- A unique zero in a ball about a conjugate-symmetric centre is fixed by
conjugate reflection when the weight is even and the symbol and forcing are
conjugate-symmetric. Uniqueness is among all complex coefficient tuples in the ball. -/
theorem conjSymmetric_of_unique_rawF {M : Type*} [AddCommGroup M] [DecidableEq M]
    {w : M → ℝ} [PosWeight w] (hw : ∀ n, w (-n) = w n) {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ℕ}
    (μ : M → Matrix (Fin L) (Fin L) ℂ) (f : Fin L → CompPoly L)
    (g c a : Fin L → WeightedLp M (WeightedScalar ℂ w) p) (r : ℝ)
    (hμ : ∀ n i j, μ (-n) i j = starRingEnd ℂ (μ n i j))
    (hg : ∀ i n, coeff (g i) (-n) = starRingEnd ℂ (coeff (g i) n))
    (hc : ∀ i n, coeff (c i) (-n) = starRingEnd ℂ (coeff (c i) n))
    (hu : ∀ x ∈ closedBall c r, rawF μ f g x = 0 → x = a)
    (ha : a ∈ closedBall c r) (hz : rawF μ f g a = 0) :
    ∀ i n, coeff (a i) (-n) = starRingEnd ℂ (coeff (a i) n) := by
  let R := WeightedLp.Pi.conjReflL (ι := Fin L) (p := p) hw
  have hfixed := (WeightedLp.Pi.conjReflL_eq_self_iff_coeff hw c).2 hc
  have hb : R a ∈ closedBall c r := hfixed ▸
    (WeightedLp.Pi.isometry_conjReflL (ι := Fin L) hw).mapsTo_closedBall c r ha
  have he : rawF μ f g (R a) = 0 := by
    funext i n
    rw [rawF_conjRefl μ f g a (R a) hμ hg (WeightedLp.Pi.coeff_conjReflL hw a) i n, hz]
    simp
  exact (WeightedLp.Pi.conjReflL_eq_self_iff_coeff hw a).1 (hu (R a) hb he)

end PolynomialSystem
end RadiiPolynomial.Fourier
