import RadiiPolynomial.Certification.IVP.Chebyshev.TC
import RadiiPolynomial.Certification.IVP.Chebyshev.Z1
import RadiiPolynomial.Certification.RadiiPolynomialQ

/-!
# Chebyshev certification adapter: the family face

`ChebCertQ` (the certificate numbers and override slots), `ChebCertQ.Checks` (all obligations
as one ℚ-decidable conjunction), `d.certified_of_Y₀Z₀` and `d.certify`.
-/

open scoped BigOperators Topology
open RadiiPolynomial MvPolyBridge RadiiPolynomial.Certification.Rational

namespace ChebyshevIVP

/-! ### The family face -/

section Face

/-- The numbers a certificate supplies beyond its bundle: the five radii-polynomial
numbers plus the five override slots (each `≥` its generated majorant, `_of_le` pattern). -/
structure ChebCertQ (L : ℕ) where
  Y₀ : ℚ
  Z₀ : ℚ
  Z₁ : ℚ
  Z₂ : ℚ
  r₀ : ℚ
  /-- override: radii `R i ≥ ‖S(ā_i)‖` (exact `SnormQ`). -/
  R : Fin L → ℚ
  /-- override: `K ≥ max_l derivativeBound (f l) R`. -/
  K : ℚ
  /-- override: `ε ≥ epsGen` (generated ε-leakage). -/
  ε : ℚ
  /-- override: `C ≥ TCnormGen` (generated `‖TC‖` constant). -/
  C : ℚ
  /-- override: `B ≥ 2 · max_l derivativeLipschitzBound (f l) (R + 2 r₀)`. -/
  B : ℚ

variable {L : ℕ} [NeZero L]

/-- The component caps used by the derivative and trajectory estimates. -/
abbrev ChebCertQ.ChecksCentre (C : ChebCertQ L) {N : ℕ} (q : IVP.HeadData L N) : Prop :=
  ∀ i, SnormQ N q.abar_Q q.ν_q i ≤ C.R i

/-- The maximum of the checked component caps. -/
def ChebCertQ.centreCap (C : ChebCertQ L) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty C.R

theorem ChebCertQ.le_centreCap (C : ChebCertQ L) (i : Fin L) : C.R i ≤ C.centreCap :=
  Finset.le_sup' C.R (Finset.mem_univ i)

/-- All ℚ-decidable obligations, on the raw `ChebyshevData` fields (ν-free: one
`decide +kernel`). The first conjunct is the exact family-neutral defect clause
(`DefectExact`). The literals are recipe constants of the library lemmas the conjuncts feed:
* `ν_q / (N + 1)` is the tail factor of `chebyshev_Z₁_le_relaxed` (the `Z₁` total);
* the `2` in `2 * derivativeLipschitzBound` is the symmetrization of the raw displacement
  (`norm_compPolyDerivative_sub_le`);
* the radii `C.R i + 2 * C.r₀` bound `‖S(cᵢ)‖` on the ball from `‖S(āᵢ)‖ ≤ C.R i` and
  `‖S(cᵢ − āᵢ)‖ ≤ 2 ‖cᵢ − āᵢ‖ ≤ 2 r₀` (`l1Chebyshev.symmetrize_norm_le`);
* the last conjunct is the radii polynomial `Z₂ r₀² − (1 − Z₀ − Z₁) r₀ + Y₀ < 0`
  (`generalRadiiPolynomial_ratCast`). -/
abbrev ChebCertQ.Checks (C : ChebCertQ L) {N : ℕ} (q : IVP.HeadData L N)
    (f : Fin L → CompPoly L) (p_q : Fin L → ℚ) : Prop :=
  q.ChecksZ₀ C.Z₀ ∧
    (∀ l, Y₀Q N q.A_col q.abar_Q q.ν_q f p_q l ≤ C.Y₀) ∧
    C.ChecksCentre q ∧
    (∀ l, CompPoly.Chebyshev.derivativeBound (f l) C.R ≤ C.K) ∧
    epsGen N q.A_col q.DF_col q.abar_Q q.ν_q f ≤ C.ε ∧
    C.ε + q.ν_q / ((N : ℚ) + 1) * C.K ≤ C.Z₁ ∧
    TCnormGen N q.A_col q.ν_q ≤ C.C ∧
    (∀ l, 2 * CompPoly.Chebyshev.derivativeLipschitzBound (f l)
      (fun i => C.R i + 2 * C.r₀) ≤ C.B) ∧
    C.C * C.B ≤ C.Z₂ ∧
    0 < C.r₀ ∧
    C.Z₂ * C.r₀ ^ 2 - (1 - C.Z₀ - C.Z₁) * C.r₀ + C.Y₀ < 0

theorem ChebCertQ.Checks.centre {C : ChebCertQ L} {N : ℕ} {q : IVP.HeadData L N}
    {f : Fin L → CompPoly L} {p : Fin L → ℚ} (h : C.Checks q f p) : C.ChecksCentre q :=
  h.2.2.1

namespace ChebyshevData

section FaceBundle

variable {ν : PosReal} {N : ℕ} [Fact (1 ≤ (ν : ℝ))]

/-- The stored centre norm is bounded by the largest checked component cap. -/
theorem norm_abar_le_of_checksCentre (d : ChebyshevData ν L N) (C : ChebCertQ L)
    (h : C.ChecksCentre d.toHeadData) : ‖d.abar‖ ≤ (C.centreCap : ℝ) := by
  have hcomp (i : Fin L) : ‖d.abar i‖ ≤ (C.centreCap : ℝ) :=
    (d.norm_abar_apply_le_of_Q i (h i)).trans (by exact_mod_cast C.le_centreCap i)
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hcomp 0))).mpr hcomp

omit [NeZero L] in
/-- Componentwise physical enclosure for any state in the certificate ball. -/
theorem abs_eval_le_of_checksCentre (d : ChebyshevData ν L N) (C : ChebCertQ L)
    (h : C.ChecksCentre d.toHeadData) {a : XCheb ν L} {t K : ℝ} (ht : |t| ≤ 1)
    (hK : ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ K)
    (ha : a ∈ Metric.closedBall d.abar (C.r₀ : ℝ)) (i : Fin L) :
    |l1Chebyshev.eval (a i) t| ≤ (C.R i : ℝ) + K * (C.r₀ : ℝ) :=
  d.abs_eval_le_of_mem_abar_ball_of_Q ht hK ha i (h i)

/-- The component bounds give one physical ball with the maximum centre cap
and the evaluator bound applied to the displacement. -/
theorem eval_mem_closedBall_of_checksCentre (d : ChebyshevData ν L N) (C : ChebCertQ L)
    (h : C.ChecksCentre d.toHeadData) {a : XCheb ν L} {t K : ℝ} (ht : |t| ≤ 1)
    (hK : ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ K)
    (ha : a ∈ Metric.closedBall d.abar (C.r₀ : ℝ)) :
    (fun i => l1Chebyshev.eval (a i) t) ∈
      Metric.closedBall (0 : Fin L → ℝ) ((C.centreCap : ℝ) + K * (C.r₀ : ℝ)) := by
  have hcomp (i : Fin L) :
      |l1Chebyshev.eval (a i) t| ≤ (C.centreCap : ℝ) + K * (C.r₀ : ℝ) := by
    have hi : (C.R i : ℝ) ≤ (C.centreCap : ℝ) := by exact_mod_cast C.le_centreCap i
    exact (d.abs_eval_le_of_checksCentre C h ht hK ha i).trans (add_le_add hi le_rfl)
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hcomp 0))]
  exact hcomp

/-- Face with `Y₀`, `Z₀` from ℚ checks and `Z₁`, `Z₂` as explicit operator bounds; `hradii` is
the radii polynomial `Z₂ r₀² − (1 − Z₀ − Z₁) r₀ + Y₀ < 0` in exact arithmetic
(`generalRadiiPolynomial_ratCast`). -/
theorem certified_of_Y₀Z₀ (d : ChebyshevData ν L N) (f : Fin L → CompPoly L)
    (p : Fin L → ℝ) (p_q : Fin L → ℚ) (hp : ∀ l, p l = (p_q l : ℝ)) {Y₀ Z₀ Z₁ Z₂ r₀ : ℚ}
    (hZ₀ : finiteBlockMatrixNormQ L N (defectCols d.A_col d.DF_col) d.ν_q ≤ Z₀)
    (hY₀ : ∀ l, Y₀Q N d.A_col d.abar_Q d.ν_q f p_q l ≤ Y₀)
    (hZ₁ : ‖d.composedApproxCLM - fderiv ℝ (d.G (banachField f) p) d.abar‖ ≤ (Z₁ : ℝ))
    (hZ₂ : ∀ c ∈ Metric.closedBall d.abar (r₀ : ℝ),
      ‖fderiv ℝ (d.G (banachField f) p) c - fderiv ℝ (d.G (banachField f) p) d.abar‖
        ≤ (Z₂ : ℝ) * (r₀ : ℝ))
    (hr₀ : 0 < r₀) (hradii : Z₂ * r₀ ^ 2 - (1 - Z₀ - Z₁) * r₀ + Y₀ < 0) :
    ∃! xTilde ∈ Metric.closedBall d.abar (r₀ : ℝ), d.G (banachField f) p xTilde = 0 :=
  d.existsUnique_of_compPoly f p (Z₂_val := (Z₂ : ℝ)) (by exact_mod_cast hr₀)
    (Y₀_le_of_Q d f p p_q hp hY₀) (d.toHeadData.Z₀_sound d.hν (tail N) hZ₀) hZ₁ hZ₂
    (generalRadiiPolynomial_neg_of_Q_const _ _ _ _ _ hradii)


/-- Interpret the rational checks. The strict finite defect is derived from
the same bounds and is available to detect raw zeros and inactive slots. -/
theorem certify (d : ChebyshevData ν L N) (f : Fin L → CompPoly L)
    (p_q : Fin L → ℚ) (C : ChebCertQ L)
    (h : C.Checks d.toHeadData f p_q) :
    let p := fun l => (p_q l : ℝ)
    (∃! a ∈ Metric.closedBall d.abar (C.r₀ : ℝ), d.G (banachField f) p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1 := by
  dsimp only
  obtain ⟨hZ₀, hY₀, hR, hK, hε, hZ₁, hC, hB, hZ₂, hr₀, hrad⟩ := h
  let p := fun l => (p_q l : ℝ)
  have hY := Y₀_le_of_Q d f p p_q (fun _ => rfl) hY₀
  have hA := d.toHeadData.Z₀_sound d.hν (tail N) hZ₀
  have hD := Z₁_le_of_Q d f p hR hK hε hZ₁
  have hLip := Z₂_le_of_Q d f p hR hr₀.le hC hB hZ₂
  have hr : (0 : ℝ) < (C.r₀ : ℝ) := by exact_mod_cast hr₀
  have hPoly := generalRadiiPolynomial_neg_of_Q_const C.Y₀ C.Z₀ C.Z₁ C.Z₂ C.r₀ hrad
  exact ⟨d.existsUnique_of_compPoly f p hr hY hA hD hLip hPoly,
    d.defect_finBlockNorm_lt_one_of_radii (banachField f) p hr hY hA hD hLip hPoly⟩

end FaceBundle

end ChebyshevData

end Face

end ChebyshevIVP
