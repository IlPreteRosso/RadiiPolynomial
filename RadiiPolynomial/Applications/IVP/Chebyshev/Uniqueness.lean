import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Separation

/-!
# Uniqueness of the Chebyshev coefficients of a solution

A certificate gives a zero that is unique in a ball around the centre. The raw coefficient rows,
together with zero negative slots, have at most one solution in the whole weighted space: two
solutions of the rows represent two trajectories with the same initial value, the initial value
problem has one trajectory, and the trajectory determines the coefficients.

A zero of the returned map satisfies the raw rows when the finite defect is less than one. A zero
found in a small ball is then the only zero in every larger ball (`existsUnique_of_le`).

These theorems compare coefficient elements. `IsSolution.eqOn_of_compPoly` compares functions, and
its competitor needs no Chebyshev series.
-/

open RadiiPolynomial MvPolyBridge Set
open l1Chebyshev (toSeq eval)

namespace ChebyshevIVP

variable {ν : PosReal} [Fact (1 ≤ (ν : ℝ))] {L : ℕ}

/-- The raw rows of a locally Lipschitz field have at most one solution with zero negative slots.
The hypotheses `hφx` and `hφy` say that the coefficient field `φ` represents `g` along each of the
two elements. -/
theorem coeff_unique {φ : XCheb ν L → Fin L → l1Chebyshev ν} {g : (Fin L → ℝ) → Fin L → ℝ}
    (hg : LocallyLipschitz g) (p : Fin L → ℝ) {x y : XCheb ν L}
    (hφx : ∀ l t, t ∈ Icc (-1 : ℝ) 1 → eval (φ x l) t = g (fun i => eval (x i) t) l)
    (hφy : ∀ l t, t ∈ Icc (-1 : ℝ) 1 → eval (φ y l) t = g (fun i => eval (y i) t) l)
    (hx : ∀ i n, chebyshevIvpCoeffs φ p x i n = 0)
    (hx' : ∀ i k, toSeq (x i) (Int.negSucc k) = 0)
    (hy : ∀ i n, chebyshevIvpCoeffs φ p y i n = 0)
    (hy' : ∀ i k, toSeq (y i) (Int.negSucc k) = 0) : x = y := by
  obtain ⟨a₀, a₁, a₂, -⟩ := solves_ODE_of_F_zero φ p x g hφx hx
  obtain ⟨b₀, b₁, b₂, -⟩ := solves_ODE_of_F_zero φ p y g hφy hy
  have e := eqOn_Icc_of_lipschitzOnWith_nhds (fun t _ => hg _) a₁ b₁ a₂ b₂
    (funext fun l => (a₀ l).trans (b₀ l).symm)
  exact funext fun i => l1Chebyshev.eq_of_eval_eq (hx' i) (hy' i) fun t ht => congrFun (e ht) i

/-- The raw rows of a polynomial field have at most one solution with zero negative slots. -/
theorem coeff_unique_of_compPoly (f : Fin L → CompPoly L) (p : Fin L → ℝ) {x y : XCheb ν L}
    (hx : ∀ i n, chebyshevIvpCoeffs (banachField f) p x i n = 0)
    (hx' : ∀ i k, toSeq (x i) (Int.negSucc k) = 0)
    (hy : ∀ i n, chebyshevIvpCoeffs (banachField f) p y i n = 0)
    (hy' : ∀ i k, toSeq (y i) (Int.negSucc k) = 0) : x = y :=
  coeff_unique (φ := banachField f) (IVP.locallyLipschitz_vectorField f) p
    (fun l _ ht => CompPoly.Chebyshev.eval_eval (f l) x (abs_le.mpr ht))
    (fun l _ ht => CompPoly.Chebyshev.eval_eval (f l) y (abs_le.mpr ht)) hx hx' hy hy'

/-- A certified zero is the only zero in every larger ball. The premise `h` is the pair that a
certificate returns: the unique zero in the ball of radius `r`, and the bound of the finite defect.
The defect bound gives the raw rows of every zero of the returned map, and the raw rows have at most
one solution in the whole space. The proof takes from the first part of `h` only that a zero exists;
its uniqueness in the smaller ball is not used. -/
theorem existsUnique_of_le {N : ℕ} [NeZero L] (d : ChebyshevData ν L N) (f : Fin L → CompPoly L)
    (p : Fin L → ℝ) {r R : ℝ}
    (h : (∃! a ∈ Metric.closedBall d.abar r, d.G (banachField f) p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1) (hr : r ≤ R) :
    ∃! a ∈ Metric.closedBall d.abar R, d.G (banachField f) p a = 0 := by
  obtain ⟨⟨a, ⟨ha, hG⟩, -⟩, hd⟩ := h
  have raw := d.G_eq_zero_iff_chebyshevIvpCoeffs_eq_zero (banachField f) p hd
  exact ⟨a, ⟨Metric.closedBall_subset_closedBall hr ha, hG⟩, fun b hb =>
    coeff_unique_of_compPoly f p ((raw b).1 hb.2).1 ((raw b).1 hb.2).2
      ((raw a).1 hG).1 ((raw a).1 hG).2⟩

end ChebyshevIVP
