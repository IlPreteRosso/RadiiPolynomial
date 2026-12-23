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

/-- For an even weight, a head closed under negation, a conjugate-symmetric symbol and forcing, and
a head operator that commutes with the conjugate reflection, the preconditioned map commutes with
it. The symbol need not be invertible off the head. -/
theorem conjReflL_G {M : Type*} [AddCommGroup M] [DecidableEq M]
    {w : M → ℝ} [PosWeight w] (hw : ∀ n, w (-n) = w n)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] [p.HolderConjugate q] {K : ℝ}
    (h : RowBound (FiberTrivialization.weight (E := WeightedScalar ℂ w)) q K) {L : ℕ}
    (F : Finset M) (hF : ∀ n, -n ∈ F ↔ n ∈ F) (μ : M → Matrix (Fin L) (Fin L) ℂ)
    (hd : ∀ i j, BddAbove (Set.range fun n => ‖WeightedLp.Pi.tailSymbol (F : Set M) μ n i j‖))
    (Mh : (Fin L → WeightedLp M (WeightedScalar ℂ w) p) →L[ℂ]
      (Fin L → WeightedLp M (WeightedScalar ℂ w) p))
    (f : Fin L → CompPoly L) (g : Fin L → WeightedLp M (WeightedScalar ℂ w) p)
    (hμ : ∀ n i j, μ (-n) i j = starRingEnd ℂ (μ n i j))
    (hMh : ∀ v, WeightedLp.Pi.conjReflL hw (Mh v) = Mh (WeightedLp.Pi.conjReflL hw v))
    (hg : ∀ i n, coeff (g i) (-n) = starRingEnd ℂ (coeff (g i) n))
    (a : Fin L → WeightedLp M (WeightedScalar ℂ w) p) :
    WeightedLp.Pi.conjReflL hw (G h F μ hd Mh f g a) =
      G h F μ hd Mh f g (WeightedLp.Pi.conjReflL hw a) := by
  have hT : ∀ n i j, WeightedLp.Pi.tailSymbol (F : Set M) μ (-n) i j =
      starRingEnd ℂ (WeightedLp.Pi.tailSymbol (F : Set M) μ n i j) := fun n i j => by
    by_cases hn : n ∈ F
    · rw [WeightedLp.Pi.tailSymbol_of_mem (Finset.mem_coe.2 ((hF n).2 hn)),
        WeightedLp.Pi.tailSymbol_of_mem (Finset.mem_coe.2 hn), Matrix.zero_apply, map_zero]
    · rw [WeightedLp.Pi.tailSymbol_of_notMem (mt Finset.mem_coe.1 (mt (hF n).1 hn)),
        WeightedLp.Pi.tailSymbol_of_notMem (mt Finset.mem_coe.1 hn),
        show μ (-n) = (μ n).conjTranspose.transpose from Matrix.ext (hμ n),
        ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]
      rfl
  have hN : ∀ i n, coeff (polyTerm h f (WeightedLp.Pi.conjReflL hw a) i) n =
      starRingEnd ℂ (coeff (polyTerm h f a i) (-n)) := fun i n => by
    rw [coeff_polyTerm, coeff_polyTerm]
    exact PolynomialFace.rawEval_conjRefl (f i) _ _ (WeightedLp.Pi.coeff_conjReflL hw a) n
  have hμ' : ∀ n i j, μ n i j = starRingEnd ℂ (μ (-n) i j) := fun n i j => by
    simpa only [neg_neg] using hμ (-n) i j
  have hT' : ∀ n i j, WeightedLp.Pi.tailSymbol (F : Set M) μ n i j =
      starRingEnd ℂ (WeightedLp.Pi.tailSymbol (F : Set M) μ (-n) i j) := fun n i j => by
    simpa only [neg_neg] using hT (-n) i j
  have hg' : ∀ i n, coeff (g i) n = starRingEnd ℂ (coeff (g i) (-n)) := fun i n => by
    simpa only [neg_neg] using hg i (-n)
  rw [G_apply, G_apply, map_sub, map_add, hMh]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg Mh ?_) ?_) ?_
  · refine funext fun i => ext_coeff (funext fun n => ?_)
    simp only [WeightedLp.Pi.coeff_conjReflL, Pi.sub_apply, coeff_sub,
      WeightedLp.Pi.coeff_headDiag, WeightedLp.Pi.headProj_apply, coeff_headProj, hF, hN]
    split_ifs
    · simp only [map_sub, map_sum, map_mul, ← hμ', ← hg']
    · simp only [sub_zero, map_zero]
  · refine funext fun i => ext_coeff (funext fun n => ?_)
    simp only [WeightedLp.Pi.coeff_conjReflL, WeightedLp.Pi.tailProj_apply, coeff_tailProj, hF]
    split_ifs
    · exact map_zero _
    · rfl
  · refine funext fun i => ext_coeff (funext fun n => ?_)
    simp only [WeightedLp.Pi.coeff_conjReflL, WeightedLp.Pi.coeff_tailDiag, Pi.add_apply,
      coeff_add, hN, map_sum, map_mul, map_add, ← hT', ← hg']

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
