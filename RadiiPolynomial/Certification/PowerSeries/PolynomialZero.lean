import RadiiPolynomial.Certification.PowerSeries.Input
import RadiiPolynomial.Applications.PowerSeries.PolynomialZero
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.FiniteArray
import RadiiPolynomial.Algebra.Polynomial.CompPoly.WeightedL1
import RadiiPolynomial.Certification.Rational.Matrix
import RadiiPolynomial.Certification.Witness
import RadiiPolynomial.Certification.Rational.Grid
import RadiiPolynomial.Certification.RadiiPolynomialQ


/-! # Validated polynomial equations on geometric weighted power series

A finite forcing and polynomial specify the exact equation after interpretation
at a weight. A Newton proposal consists of a finite centre and inverse columns.
Their signed head defect, analytic tail mismatch and radius-dependent curvature
are computed before testing the rational margin. No separately guessed costs
are required. External upper bounds can certify the same test by domination.
-/
open MvPolyBridge
open RadiiPolynomial.l1Weighted (leftMul leftMul_apply norm_leftMul_le)

namespace RadiiPolynomial


namespace SeriesPolynomialTest
variable (d : SeriesPolynomialTest)

/-- `x̄` coefficients. -/
def a (k : ℕ) : ℚ := d.candidate.centerCoeffs.getD k 0
/-- `c` coefficients. -/
def cq (k : ℕ) : ℚ := d.equation.forcingCoeffs.getD k 0
/-- `F(x̄) = P(x̄) - c` coefficientwise (the `CompPoly` coefficient interpreter). -/
def FQ (n : ℕ) : ℚ := d.equation.polynomial.evalCoeffSeq (fun _ => d.a) n - d.cq n
/-- Coefficients of `P′(x̄)`, `P′ = pderiv 0 P` (the `CompPoly` formal derivative). -/
def dQ (n : ℕ) : ℚ := (d.equation.polynomial.pderiv 0).evalCoeffSeq (fun _ => d.a) n
/-- Tail diagonal of `A`: the exact reciprocal of `(P′(x̄))₀`. -/
def tailQ : ℚ := 1 / d.dQ 0
/-- Support bound for `F(x̄)` (≥ N), from the syntax of `P` and the supports. -/
def M : ℕ := max d.candidate.N (CompPoly.supportBound d.candidate.N d.equation.polynomial) + d.equation.forcingCoeffs.size
/-- Support bound for `P′(x̄)`, from the syntax of `P′`. -/
def K₁ : ℕ := CompPoly.supportBound d.candidate.N (d.equation.polynomial.pderiv 0)
/-- `A F(x̄)` coefficientwise. -/
def actQ (n : ℕ) : ℚ :=
  if n ≤ d.candidate.N then ∑ k : Fin (d.candidate.N + 1), (d.candidate.inverseCols k).getD n 0 * d.FQ k
  else d.tailQ * d.FQ n
/-- Exact ℚ value of `‖A F(x̄)‖`. -/
def Y₀Q : ℚ := ∑ n ∈ Finset.Icc 0 d.M, |d.actQ n| * d.νq ^ n
/-- Columns of `DF^(N)(x̄)`: the lower-triangular Cauchy matrix of `P′(x̄)`. -/
def DFcols (j : Fin (d.candidate.N + 1)) : Array ℚ :=
  Array.ofFn fun i : Fin (d.candidate.N + 1) => if (j : ℕ) ≤ i then d.dQ ((i : ℕ) - j) else 0
/-- Columns of `I - A·DF^(N)`. -/
def defectCols (j : Fin (d.candidate.N + 1)) : Array ℚ :=
  Array.ofFn fun i : Fin (d.candidate.N + 1) => defectMatQ d.candidate.inverseCols d.DFcols i j
/-- Exact ℚ value of the finite `Z₀`. -/
def Z₀Q : ℚ := finWeightedMatrixNormQ d.defectCols d.νq
/-- Exact ℚ `Z₁ = |tail(A)| · ‖P′(x̄) - (P′(x̄))₀·1‖`, summed over the support of `P′(x̄)`. -/
def Z₁Q : ℚ := |d.tailQ| *
  ∑ n ∈ Finset.Icc 0 d.K₁, |d.dQ n - (if n = 0 then d.dQ 0 else 0)| * d.νq ^ n
/-- Exact ℚ value of `‖x̄‖`. -/
def abarNormQ : ℚ := ∑ n ∈ Finset.Icc 0 d.candidate.N, |d.a n| * d.νq ^ n
/-- `Z₂ = derivativeLipschitzBound P (‖x̄‖ + r₀) · max(‖A_fin‖, |tail(A)|)`. -/
def Z₂Q (r : ℚ) : ℚ := d.equation.polynomial.derivativeLipschitzBound (fun _ => d.abarNormQ + r) *
  max (finWeightedMatrixNormQ d.candidate.inverseCols d.νq) |d.tailQ|


def boundsAt (r : ℚ) : NewtonBoundsQ := ⟨d.Y₀Q, d.Z₀Q, d.Z₁Q, d.Z₂Q r⟩

def Accepts (r : ℚ) : Prop :=
  0 < d.νq ∧ d.dQ 0 ≠ 0 ∧ d.candidate.centerCoeffs.size ≤ d.candidate.N + 1 ∧
    d.Z₀Q < 1 ∧ (d.boundsAt r).Accepts r

instance (r : ℚ) : Decidable (d.Accepts r) := by unfold Accepts; infer_instance

/-- A previous set of outward caps can verify exactly the same computed test. -/
theorem accepts_of_bounds {r : ℚ} {cap : NewtonBoundsQ}
    (hw : 0 < d.νq) (ht : d.dQ 0 ≠ 0)
    (hs : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1)
    (hc : cap.Dominates (d.boundsAt r)) (hhead : cap.Z₀ < 1) (hr : cap.Accepts r) :
    d.Accepts r :=
  ⟨hw, ht, hs, hc.2.1.trans_lt hhead, NewtonBoundsQ.accepts_of_dominates hc hr⟩

/-! ### ℝ objects -/

/-- The real data read off the rational record: `A` has the cast columns and the tail
`1/(P′(x̄))₀`; `P′(x̄)` has the cast coefficients `dQ`. Reducible, so that `d.toReal.N` and
`d.candidate.N` are the same index for rewriting. -/
noncomputable abbrev toReal : PolyZeroReal where
  P := d.equation.polynomial
  N := d.candidate.N
  Afin i j := (((d.candidate.inverseCols j).getD (i : ℕ) 0 : ℚ) : ℝ)
  tail := ((d.tailQ : ℚ) : ℝ)
  dcoef n := ((d.dQ n : ℚ) : ℝ)

variable {d}

lemma a_eq_zero_of_lt (h : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) (k : ℕ) (hk : d.candidate.N < k) : d.a k = 0 := by
  simp [a, Array.getD_eq_getD_getElem?, show d.candidate.centerCoeffs.size ≤ k by omega]

lemma cq_eq_zero_of_le (k : ℕ) (hk : d.equation.forcingCoeffs.size ≤ k) : d.cq k = 0 := by
  simp [cq, Array.getD_eq_getD_getElem?, hk]

lemma FQ_eq_zero (h : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) (n : ℕ) (hn : d.M < n) : d.FQ n = 0 := by
  unfold SeriesPolynomialTest.M at hn
  rw [SeriesPolynomialTest.FQ, CompPoly.evalCoeffSeq_eq_zero_of_support d.candidate.N d.equation.polynomial (fun _ => d.a)
    (fun _ k hk => a_eq_zero_of_lt h k hk) n (by omega), cq_eq_zero_of_le n (by omega),
    sub_zero]

lemma dQ_eq_zero (h : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) (n : ℕ) (hn : d.K₁ < n) : d.dQ n = 0 :=
  CompPoly.evalCoeffSeq_eq_zero_of_support d.candidate.N (d.equation.polynomial.pderiv 0) (fun _ => d.a)
    (fun _ k hk => a_eq_zero_of_lt h k hk) n hn

/-- The tail of `A` is the reciprocal of the tail of `A†`. -/
private lemma tail_mul_dcoef (h0 : d.dQ 0 ≠ 0) : d.toReal.tail * d.toReal.dcoef 0 = 1 := by
  have h0' : ((d.dQ 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h0
  show ((d.tailQ : ℚ) : ℝ) * ((d.dQ 0 : ℚ) : ℝ) = 1
  simp only [SeriesPolynomialTest.tailQ]
  push_cast
  field_simp

section Bounds
variable {ν : PosReal} (hν : (ν : ℝ) = (d.νq : ℝ)) {xbar c : l1Weighted ν}
  (hx : ∀ n, l1Weighted.toSeq xbar n = (d.a n : ℝ))
  (hc : ∀ n, l1Weighted.toSeq c n = (d.cq n : ℝ))
include hν hx hc

omit hν hc in
/-- `P′(x̄)` coefficientwise = ℚ cast. -/
lemma D_toSeq (n : ℕ) :
    l1Weighted.toSeq ((d.equation.polynomial.pderiv 0).evalBanach (fun _ => xbar)) n = (d.dQ n : ℝ) :=
  CompPoly.toSeq_evalBanach_eq_evalCoeffSeq _ _ (fun _ => d.a) (fun _ k => hx k) n

omit hν in
/-- `F(x̄)` coefficientwise = ℚ cast. -/
lemma F_toSeq (n : ℕ) : l1Weighted.toSeq (CompPoly.polyMap d.equation.polynomial c xbar) n = (d.FQ n : ℝ) := by
  rw [CompPoly.polyMap, l1Weighted.sub_toSeq,
    CompPoly.toSeq_evalBanach_eq_evalCoeffSeq _ _ (fun _ => d.a) (fun _ k => hx k) n, hc,
    SeriesPolynomialTest.FQ, Rat.cast_sub]

/-- `Y₀` from the exact ℚ value. -/
lemma Y₀_le {y : ℚ} (h : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) (hY : d.Y₀Q ≤ y) :
    ‖d.toReal.A.toScalarCLM (ν := ν) (CompPoly.polyMap d.equation.polynomial c xbar)‖ ≤ (y : ℝ) := by
  rw [ScalarBlockDiagData.norm_toScalarCLM_action_eq_Icc_sum _ _ d.M
    (by show d.candidate.N ≤ d.M; unfold SeriesPolynomialTest.M; omega)
    (fun n hn => by rw [F_toSeq hx hc, FQ_eq_zero h n hn, Rat.cast_zero])]
  have hact : ∀ n, l1Weighted.toSeq (d.toReal.A.toScalarCLM (ν := ν)
      (CompPoly.polyMap d.equation.polynomial c xbar)) n = (d.actQ n : ℝ) := by
    intro n
    rw [PolyZeroReal.A_toSeq]
    dsimp only [SeriesPolynomialTest.toReal]
    simp only [SeriesPolynomialTest.actQ, F_toSeq hx hc]
    split_ifs <;> push_cast <;> rfl
  simp_rw [hact, hν]
  have hR : ((d.Y₀Q : ℚ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hY
  unfold SeriesPolynomialTest.Y₀Q at hR
  push_cast at hR
  exact hR

omit hx hc in
/-- Finite defect norm ≤ exact ℚ `Z₀Q`. -/
lemma defect_le :
    FiniteWeightedNorm.finWeightedMatrixNorm ν
      (1 - d.toReal.A.finBlock0 * d.toReal.Adag.finBlock0) ≤ (d.Z₀Q : ℝ) :=
  FiniteWeightedNorm.finWeightedMatrixNorm_le_of_Q_le _ d.defectCols d.νq
    (fun j i => by
      rw [defectMatQ_correct d.toReal.A.finBlock0 d.toReal.Adag.finBlock0 d.candidate.inverseCols d.DFcols
        (fun j i => rfl)
        (fun j i => by
          rw [SeriesPolynomialTest.DFcols, Certification.Rational.getD_ofFn_fin]
          show (if (j : ℕ) ≤ i then ((d.dQ ((i : ℕ) - j) : ℚ) : ℝ) else 0) = _
          split_ifs <;> push_cast <;> rfl) i j]
      simp only [SeriesPolynomialTest.defectCols, Certification.Rational.getD_ofFn_fin])
    hν le_rfl

omit hx hc in
/-- `Z₀` from the exact ℚ value. -/
lemma Z₀_le {z₀ : ℚ} (h0 : d.dQ 0 ≠ 0) (hZ : d.Z₀Q ≤ z₀) :
    ‖ContinuousLinearMap.id ℝ (l1Weighted ν) -
      (d.toReal.A.toScalarCLM (ν := ν)).comp (d.toReal.Adag.toScalarCLM (ν := ν))‖ ≤
      (z₀ : ℝ) :=
  ((ScalarBlockDiagData.Z₀_le_finWeightedMatrixNorm_of_tailCancel (ν := ν) _ _
    (PolyZeroReal.tailCancel (tail_mul_dcoef h0))).trans (defect_le hν)).trans
    (by exact_mod_cast hZ)

omit hc in
/-- `Z₁` from the exact ℚ value. -/
lemma Z₁_le {z₁ : ℚ} (hsz : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) (hZ : d.Z₁Q ≤ z₁) :
    ‖(d.toReal.A.toScalarCLM (ν := ν)).comp
      (d.toReal.Adag.toScalarCLM (ν := ν) - fderiv ℝ (CompPoly.polyMap d.equation.polynomial c) xbar)‖ ≤
      (z₁ : ℝ) := by
  refine (PolyZeroReal.Z₁_le (d := d.toReal) (c := c) (fun n => D_toSeq hx n)).trans ?_
  show |((d.tailQ : ℚ) : ℝ)| *
      ‖(d.equation.polynomial.pderiv 0).evalBanach (fun _ => xbar) - ((d.dQ 0 : ℚ) : ℝ) • (1 : l1Weighted ν)‖ ≤
      (z₁ : ℝ)
  set D := (d.equation.polynomial.pderiv 0).evalBanach (fun _ => xbar)
  have hseq : ∀ n, l1Weighted.toSeq (D - ((d.dQ 0 : ℚ) : ℝ) • (1 : l1Weighted ν)) n =
      ((d.dQ n - (if n = 0 then d.dQ 0 else 0) : ℚ) : ℝ) := by
    intro n
    rw [l1Weighted.sub_toSeq, l1Weighted.smul_toSeq, l1Weighted.one_toSeq_eq, D_toSeq hx]
    split_ifs <;> push_cast <;> ring
  have hnorm : ‖D - ((d.dQ 0 : ℚ) : ℝ) • (1 : l1Weighted ν)‖ =
      ∑ n ∈ Finset.Icc 0 d.K₁, |((d.dQ n - (if n = 0 then d.dQ 0 else 0) : ℚ) : ℝ)| *
        (d.νq : ℝ) ^ n := by
    rw [l1Weighted.norm_eq_Icc_sum_of_support _ d.K₁ (fun n hn => by
      rw [hseq, dQ_eq_zero hsz n hn, ite_eq_right (by omega)]; simp)]
    simp_rw [hseq, hν]
  have hR : ((d.Z₁Q : ℚ) : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast hZ
  unfold SeriesPolynomialTest.Z₁Q at hR
  push_cast at hR
  rw [hnorm]
  push_cast
  exact hR

omit hx hc in
/-- `‖A‖` from the exact ℚ column norms. -/
lemma norm_A_le :
    ‖d.toReal.A.toScalarCLM (ν := ν)‖ ≤
      ((max (finWeightedMatrixNormQ d.candidate.inverseCols d.νq) |d.tailQ| : ℚ) : ℝ) :=
  norm_toScalarCLM_le_of_Q (ν := ν) d.toReal.A d.candidate.inverseCols d.νq |d.tailQ|
    (fun j i => rfl) hν
    (by simp [PolyZeroReal.A, ScalarBlockDiagData.ofParts, SeriesPolynomialTest.toReal]) le_rfl

omit hc in
/-- `‖x̄‖` = exact ℚ value. -/
lemma norm_xbar (hsz : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) : ‖xbar‖ = (d.abarNormQ : ℝ) :=
  l1Weighted.norm_eq_ratCast_sum_of_support _ _ _ hx hν d.candidate.N (a_eq_zero_of_lt hsz)

omit hc in
/-- `Z₂` from the exact ℚ value, through the polynomial-map face (any degree). -/
lemma Z₂_le {z₂ : ℚ}  {r : ℚ} (hsz : d.candidate.centerCoeffs.size ≤ d.candidate.N + 1) (hZ : d.Z₂Q r ≤ z₂) :
    ∀ c' ∈ Metric.closedBall xbar (r : ℝ),
      ‖(d.toReal.A.toScalarCLM (ν := ν)).comp
        (fderiv ℝ (CompPoly.polyMap d.equation.polynomial c) c' - fderiv ℝ (CompPoly.polyMap d.equation.polynomial c) xbar)‖ ≤
        (fun _ => (z₂ : ℝ)) (r : ℝ) * r := by
  intro c' hc'
  have hr : (0 : ℝ) ≤ r := Metric.nonempty_closedBall.mp ⟨c', hc'⟩
  have hR : ‖xbar‖ + (r : ℝ) = ((d.abarNormQ + r : ℚ) : ℝ) := by
    rw [norm_xbar hν hx hsz]; push_cast; rfl
  have h := PolyZeroReal.Z₂_le (d := d.toReal) (c := c) (r : ℝ) c' hc'
  rw [hR, ← CompPoly.derivativeLipschitzBound_ratCast] at h
  have hL : (0 : ℝ) ≤
      ((d.equation.polynomial.derivativeLipschitzBound (fun _ => d.abarNormQ + r) : ℚ) : ℝ) := by
    rw [CompPoly.derivativeLipschitzBound_ratCast]
    exact CompPoly.derivativeLipschitzBound_nonneg _ _ fun _ =>
      (add_nonneg (norm_nonneg xbar) hr).trans hR.le
  have hR2 : ((d.Z₂Q r : ℚ) : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast hZ
  unfold SeriesPolynomialTest.Z₂Q at hR2
  push_cast at hR2
  refine h.trans ?_
  show _ ≤ (z₂ : ℝ) * r
  refine mul_le_mul_of_nonneg_right ?_ hr
  refine (mul_le_mul_of_nonneg_left (norm_A_le hν) hL).trans ?_
  push_cast
  exact hR2

end Bounds


/-- External-input face: independently named exact centre and forcing are
identified by their coefficient readings. -/
theorem existsUnique_at {r : ℚ} (h : d.Accepts r) {ν : PosReal}
    (hν : (ν : ℝ) = (d.νq : ℝ)) (xbar c : l1Weighted ν)
    (hx : ∀ n, l1Weighted.toSeq xbar n = (d.a n : ℝ))
    (hc : ∀ n, l1Weighted.toSeq c n = (d.cq n : ℝ)) :
    ∃! x ∈ Metric.closedBall xbar (r : ℝ), CompPoly.polyMap d.equation.polynomial c x = 0 := by
  obtain ⟨_, ht, hs, hd, hr⟩ := h
  have hpos : (0 : ℝ) < r := by exact_mod_cast hr.1
  refine general_radii_polynomial_theorem hpos (Y₀_le hν hx hc hs le_rfl)
    (Z₀_le hν ht le_rfl) (Z₁_le hν hx hs le_rfl) (Z₂_le hν hx hs le_rfl)
    (CompPoly.differentiable_polyMap _ _) (NewtonBoundsQ.negative_real (b := d.boundsAt r) hr) ?_
  refine ScalarBlockDiagData.injective_toScalarCLM_of_finBlock_mul_close_to_one d.toReal.A
    d.toReal.Adag.finBlock0 ((defect_le hν).trans_lt (by exact_mod_cast hd)) ?_
  intro n _
  show ((d.tailQ : ℚ) : ℝ) ≠ 0
  exact_mod_cast one_div_ne_zero ht

end SeriesPolynomialTest


namespace SeriesPolynomialTest

/-- Public default. The positive weight and the true infinite-dimensional
bounds, including a zero detector, are consequences of the same finite test. -/
theorem existsUnique (d : SeriesPolynomialTest) {r : ℚ} (h : d.Accepts r) :
    ∃! x ∈ Metric.closedBall (d.candidate.center (d.weight h.1)) (r : ℝ),
      d.equation.residual x = 0 :=
  existsUnique_at (d := d) h rfl _ _ (l1Weighted.toSeq_ofRatArray _) (l1Weighted.toSeq_ofRatArray _)

/-- The root selected by the passing witness. The same root is used by
all point observations and the coefficient-space uniqueness statement. -/
noncomputable def root (d : SeriesPolynomialTest) {r : ℚ} (h : d.Accepts r) :
    l1Weighted (d.weight h.1) := (d.existsUnique h).exists.choose

theorem root_spec (d : SeriesPolynomialTest) {r : ℚ} (h : d.Accepts r) :
    d.root h ∈ Metric.closedBall (d.candidate.center (d.weight h.1)) (r : ℝ) ∧
      d.equation.residual (d.root h) = 0 := (d.existsUnique h).exists.choose_spec

theorem observe (d : SeriesPolynomialTest) {r : ℚ} (h : d.Accepts r)
    {t : ℝ} (ht : |t| ≤ (d.weight h.1 : ℝ)) :
    d.equation.polynomial.evalBanach (fun _ => l1Weighted.eval (d.root h) t) =
      l1Weighted.eval (d.equation.forcing (d.weight h.1)) t ∧
    |l1Weighted.eval (d.root h) t - l1Weighted.eval (d.candidate.center (d.weight h.1)) t|
      ≤ (r : ℝ) := by
  obtain ⟨hb, hz⟩ := d.root_spec h
  refine ⟨d.equation.eval_of_zero hz ht, ?_⟩
  have he := map_sub (l1Weighted.aeval_of_norm_le (d.weight h.1) t ht)
    (d.root h) (d.candidate.center (d.weight h.1))
  rw [l1Weighted.aeval_of_norm_le_apply_real, l1Weighted.aeval_of_norm_le_apply_real,
    l1Weighted.aeval_of_norm_le_apply_real] at he
  rw [← he]
  exact (l1Weighted.abs_eval_le _ ht).trans (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hb)

end SeriesPolynomialTest

end RadiiPolynomial
