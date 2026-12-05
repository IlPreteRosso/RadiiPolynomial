import LeanCert.Core.IntervalRat.Basic
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation

/-!
# Exact rational interval interpretation of computable polynomials

An interval box describes real inputs coordinate by coordinate. Each constructor of
`CompPoly` has an interval operation whose real membership theorem gives the
corresponding containment step.
-/

namespace RadiiPolynomial.Certification.FinitePolynomial

open LeanCert.Core MvPolyBridge

/-- A finite coordinate box with rational endpoints. -/
abbrev Box (n : ℕ) := Fin n → IntervalRat

/-- The real point `x` belongs to every coordinate interval of `box`. -/
def Box.Contains {n : ℕ} (box : Box n) (x : Fin n → ℝ) : Prop :=
  ∀ i, x i ∈ box i

/-- Widening a box keeps every point described by its original coordinates. -/
theorem Box.Contains.mono {n : ℕ} {inner outer : Box n} {x : Fin n → ℝ}
    (hx : inner.Contains x)
    (h : ∀ i, ∀ {t : ℝ}, t ∈ inner i → t ∈ outer i) :
    outer.Contains x :=
  fun i => h i (hx i)

/-- The numerical operations of the rational interval interpreter. -/
def intervalOps : CompPoly.Ops IntervalRat where
  constant := IntervalRat.singleton
  add := IntervalRat.add
  sub := IntervalRat.sub
  mul := IntervalRat.mul
  neg := IntervalRat.neg
  scale := IntervalRat.scale

/-- The primitive interval operations preserve membership of their exact
real values. -/
theorem intervalOps_relates :
    intervalOps.Relates (CompPoly.Ops.realAlgebra ℝ) (fun I x => x ∈ I) where
  constant := fun q => IntervalRat.mem_singleton q
  add ha hb := IntervalRat.mem_add ha hb
  sub ha hb := IntervalRat.mem_sub ha hb
  mul ha hb := IntervalRat.mem_mul ha hb
  neg ha := IntervalRat.mem_neg ha
  scale := by
    intro q I x hx
    simpa only [intervalOps, CompPoly.Ops.realAlgebra, smul_eq_mul] using IntervalRat.mem_scale q hx

/-- Interpret a polynomial using rational interval operations. -/
def evalInterval {n : ℕ} (box : Box n) (p : CompPoly n) : IntervalRat :=
  CompPoly.evalWith intervalOps box p

/-- Interval evaluation contains the existing real polynomial interpretation. -/
theorem mem_evalInterval {n : ℕ} {box : Box n} {x : Fin n → ℝ} (hx : box.Contains x)
    (p : CompPoly n) : p.evalBanach x ∈ evalInterval box p := by
  have h := intervalOps_relates.evalWith hx p
  simpa only [evalInterval, CompPoly.evalWith_realAlgebra] using h

/-- Compute the signed interval sum. `Fin n` is the full index range. -/
def sumIntervals : {n : ℕ} → (Fin n → IntervalRat) → IntervalRat
  | 0, _ => IntervalRat.singleton 0
  | n + 1, x => (x 0).add (sumIntervals fun i : Fin n => x i.succ)

/-- A sum of exact real inputs belongs to the sum of their enclosing intervals. -/
theorem mem_sumIntervals {n : ℕ} {box : Box n} {x : Fin n → ℝ} (hx : box.Contains x) :
    (∑ i, x i) ∈ sumIntervals box := by
  induction n with
  | zero => simpa [sumIntervals] using IntervalRat.mem_singleton 0
  | succ n ih =>
      rw [Fin.sum_univ_succ, sumIntervals]
      exact IntervalRat.mem_add (hx 0) (ih fun i => hx i.succ)

/-- Absolute magnitude cap of the real points in an interval. -/
def absCap (I : IntervalRat) : ℚ := max |I.lo| |I.hi|

theorem norm_le_absCap {I : IntervalRat} {x : ℝ} (hx : x ∈ I) : ‖x‖ ≤ (absCap I : ℝ) := by
  obtain ⟨hl, hu⟩ := IntervalRat.mem_def x I |>.mp hx
  rw [Real.norm_eq_abs, absCap, Rat.cast_max, Rat.cast_abs, Rat.cast_abs, abs_le]
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl)
  · exact hu.trans ((le_abs_self _).trans (le_max_right _ _))

end RadiiPolynomial.Certification.FinitePolynomial
