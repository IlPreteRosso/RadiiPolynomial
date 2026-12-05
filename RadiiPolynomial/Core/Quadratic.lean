import RadiiPolynomial.Core.Theorem
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Quadratic maps and their radii theorem

For `f x = c + L x + B x x`, the bilinear map `B` need not be symmetric.
Calculus uses normed spaces only. The radii theorem adds completeness of the domain and
explicit real scalar structures, and consumes the bound on `C + C.flip`, where `C z h = A (B z h)`.
-/

noncomputable section

namespace RadiiPolynomial

open ContinuousLinearMap Metric

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An affine map plus a bounded bilinear map evaluated on the diagonal. -/
def quadMap (c : F) (L : E →L[𝕜] F) (B : E →L[𝕜] E →L[𝕜] F) (x : E) : F :=
  c + L x + B x x

/-- The derivative expression retains both orders of the bilinear arguments. -/
abbrev quadDeriv (L : E →L[𝕜] F) (B : E →L[𝕜] E →L[𝕜] F) (x : E) : E →L[𝕜] F :=
  L + B x + B.flip x

/-- The derivative of a quadratic map, without completeness or symmetry assumptions. -/
theorem hasFDerivAt_quadMap (c : F) (L : E →L[𝕜] F)
    (B : E →L[𝕜] E →L[𝕜] F) (x : E) :
    HasFDerivAt (quadMap c L B) (quadDeriv L B x) x := by
  have hB := B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have hD : B.precompR E x (ContinuousLinearMap.id 𝕜 E) +
      B.precompL E (ContinuousLinearMap.id 𝕜 E) x = B x + B.flip x := by
    ext h
    simp
  have h := ((hasFDerivAt_const c x).add L.hasFDerivAt).add (hB.congr_fderiv hD)
  change HasFDerivAt (quadMap c L B) ((0 + L) + (B x + B.flip x)) x at h
  simpa only [quadDeriv, zero_add, add_assoc] using h

/-- Apply the preconditioner to the output of the bilinear map. -/
def quadComp (A : F →L[𝕜] E) (B : E →L[𝕜] E →L[𝕜] F) : E →L[𝕜] E →L[𝕜] E :=
  (ContinuousLinearMap.compL 𝕜 E F E A).comp B

@[simp] theorem quadComp_apply (A : F →L[𝕜] E) (B : E →L[𝕜] E →L[𝕜] F) (z h : E) :
    quadComp A B z h = A (B z h) := rfl

/-- The exact derivative difference uses the symmetrized preconditioned bilinear map. -/
theorem comp_quadDeriv_sub (A : F →L[𝕜] E) (L : E →L[𝕜] F)
    (B : E →L[𝕜] E →L[𝕜] F) (y x : E) :
    A.comp (quadDeriv L B y - quadDeriv L B x) =
      (quadComp A B + (quadComp A B).flip) (y - x) := by
  ext h
  simp only [quadDeriv, comp_apply, sub_apply, add_apply, flip_apply, quadComp_apply,
    map_sub, map_add]
  abel

/-- A curvature bound for a quadratic map, before restricting to a ball. -/
theorem norm_comp_quadDeriv_sub_le (A : F →L[𝕜] E) (L : E →L[𝕜] F)
    (B : E →L[𝕜] E →L[𝕜] F) (y x : E) :
    ‖A.comp (quadDeriv L B y - quadDeriv L B x)‖ ≤
      ‖quadComp A B + (quadComp A B).flip‖ * ‖y - x‖ := by
  rw [comp_quadDeriv_sub]
  exact ContinuousLinearMap.le_opNorm _ _

/-- The usual twice-the-norm estimate is a sufficient bound for the primary curvature socket. -/
theorem norm_quadComp_add_flip_le (A : F →L[𝕜] E) (B : E →L[𝕜] E →L[𝕜] F) :
    ‖quadComp A B + (quadComp A B).flip‖ ≤ 2 * ‖quadComp A B‖ := by
  simpa only [opNorm_flip, two_mul] using norm_add_le (quadComp A B) (quadComp A B).flip

section Radii

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The signed step bound obtained from a centre linear approximation and the
quadratic variation. The real restriction here is for the convex segment argument. -/
theorem dist_quadStep_le
    {c : F} {L : E →L[𝕜] F} {B : E →L[𝕜] E →L[𝕜] F}
    {xBar x y : E} {A : F →L[𝕜] E} {A_dagger : E →L[𝕜] F}
    {Z₀ Z₁ Z₂ r : ℝ}
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 E - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - quadDeriv L B xBar)‖ ≤ Z₁)
    (hZ₂ : ‖quadComp A B + (quadComp A B).flip‖ ≤ Z₂)
    (hx : x ∈ closedBall xBar r) (hy : y ∈ closedBall xBar r) :
    dist (x - A (quadMap c L B x)) (y - A (quadMap c L B y)) ≤
      (Z₀ + Z₁ + Z₂ * r) * dist x y := by
  let T (z : E) := z - A (quadMap c L B z)
  let DT (z : E) := (ContinuousLinearMap.id 𝕜 E - A.comp (quadDeriv L B z)).restrictScalars ℝ
  have hDT (z) (_ : z ∈ closedBall xBar r) :
      HasFDerivWithinAt T (DT z) (closedBall xBar r) z :=
    ((hasFDerivAt_id z).sub
      ((A.hasFDerivAt.comp z (hasFDerivAt_quadMap c L B z)).restrictScalars ℝ)).hasFDerivWithinAt
  have hbound (z) (hz : z ∈ closedBall xBar r) : ‖DT z‖ ≤ Z₀ + Z₁ + Z₂ * r := by
    dsimp only [DT]
    rw [ContinuousLinearMap.norm_restrictScalars]
    apply norm_id_sub_comp_le_Z_bound hZ₀ hZ₁
    exact (norm_comp_quadDeriv_sub_le A L B z xBar).trans
      (mul_le_mul (show ‖quadComp A B + (quadComp A B).flip‖ ≤ Z₂ from hZ₂)
        (by simpa only [mem_closedBall, dist_eq_norm] using hz) (norm_nonneg _)
        ((norm_nonneg _).trans hZ₂))
  simpa only [T, dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hDT hbound (convex_closedBall xBar r) hy hx

/-- The four bounds of a signed quadratic step give its centre displacement and
uniform secant bound on the validation ball. Radii negativity makes the step inward
and its factor strictly less than one. The bound `Z₀ ≤ q` also allows a caller to
deduce a strict defect bound for a separate raw-zero detector. -/
theorem quadStep_bounds
    {c : F} {L : E →L[𝕜] F} {B : E →L[𝕜] E →L[𝕜] F}
    {xBar : E} {A : F →L[𝕜] E} {A_dagger : E →L[𝕜] F}
    {Y₀ Z₀ Z₁ Z₂ r : ℝ}
    (hr : 0 < r)
    (hY₀ : ‖A (quadMap c L B xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 E - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - quadDeriv L B xBar)‖ ≤ Z₁)
    (hZ₂ : ‖quadComp A B + (quadComp A B).flip‖ ≤ Z₂)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r < 0) :
    let T := fun x => x - A (quadMap c L B x)
    let q := Z₀ + Z₁ + Z₂ * r
    0 ≤ q ∧ Z₀ ≤ q ∧ q < 1 ∧ dist (T xBar) xBar ≤ Y₀ ∧ Y₀ + q * r ≤ r ∧
      ∀ x ∈ closedBall xBar r, ∀ y ∈ closedBall xBar r, dist (T x) (T y) ≤ q * dist x y := by
  let q := Z₀ + Z₁ + Z₂ * r
  have hcurvature := mul_nonneg ((norm_nonneg _).trans hZ₂) hr.le
  have hZ₀q : Z₀ ≤ q := by
    dsimp only [q]
    linarith [(norm_nonneg _).trans hZ₁]
  refine ⟨((norm_nonneg _).trans hZ₀).trans hZ₀q, hZ₀q,
    general_radii_poly_neg_implies_Z_lt_one ((norm_nonneg _).trans hY₀) hr hrad, ?_, ?_,
    fun _ hx _ hy => dist_quadStep_le hZ₀ hZ₁ hZ₂ hx hy⟩
  · simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hY₀
  · rw [generalRadiiPolynomial_alt_form] at hrad
    change (q - 1) * r + Y₀ < 0 at hrad
    linarith

section RealCodomain

variable [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace E]

/-- Quadratic radii theorem with an open-ball zero and invertible real derivative.
The four bounds are stated over the original scalar field. -/
theorem quadratic_radii_theorem_nondegenerate_local
    {c : F} {L : E →L[𝕜] F} {B : E →L[𝕜] E →L[𝕜] F}
    {xBar : E} {A : F →L[𝕜] E} {A_dagger : E →L[𝕜] F}
    {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖A (quadMap c L B xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 E - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - quadDeriv L B xBar)‖ ≤ Z₁)
    (hZ₂ : ‖quadComp A B + (quadComp A B).flip‖ ≤ Z₂)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0)
    (hA : Function.Injective A) :
    ∃ xTilde ∈ ball xBar r₀, quadMap c L B xTilde = 0 ∧
      ((quadDeriv L B xTilde).restrictScalars ℝ).IsInvertible ∧
      ∀ z ∈ closedBall xBar r₀, quadMap c L B z = 0 → z = xTilde := by
  refine general_radii_polynomial_theorem_nondegenerate_local
    (f := quadMap c L B) (Df := fun x => (quadDeriv L B x).restrictScalars ℝ)
    (A := A.restrictScalars ℝ) (A_dagger := A_dagger.restrictScalars ℝ)
    hr₀ hY₀ ?_ ?_ ?_ (fun x _ =>
      ((hasFDerivAt_quadMap c L B x).restrictScalars ℝ).hasFDerivWithinAt) hrad hA
  · change ‖(ContinuousLinearMap.id 𝕜 E - A.comp A_dagger).restrictScalars ℝ‖ ≤ Z₀
    rwa [ContinuousLinearMap.norm_restrictScalars]
  · change ‖(A.comp (A_dagger - quadDeriv L B xBar)).restrictScalars ℝ‖ ≤ Z₁
    rwa [ContinuousLinearMap.norm_restrictScalars]
  · intro y hy
    change ‖(A.comp (quadDeriv L B y - quadDeriv L B xBar)).restrictScalars ℝ‖ ≤ Z₂ * r₀
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (norm_comp_quadDeriv_sub_le A L B y xBar).trans
      ((mul_le_mul_of_nonneg_right hZ₂ (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy)
          ((norm_nonneg _).trans hZ₂)))

end RealCodomain

variable [CompleteSpace E]

/-- A unique closed-ball zero from the four quadratic radii bounds. -/
theorem quadratic_radii_theorem_local
    {c : F} {L : E →L[𝕜] F} {B : E →L[𝕜] E →L[𝕜] F}
    {xBar : E} {A : F →L[𝕜] E} {A_dagger : E →L[𝕜] F}
    {Y₀ Z₀ Z₁ Z₂ r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖A (quadMap c L B xBar)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id 𝕜 E - A.comp A_dagger‖ ≤ Z₀)
    (hZ₁ : ‖A.comp (A_dagger - quadDeriv L B xBar)‖ ≤ Z₁)
    (hZ₂ : ‖quadComp A B + (quadComp A B).flip‖ ≤ Z₂)
    (hrad : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂) r₀ < 0)
    (hA : Function.Injective A) :
    ∃! xTilde ∈ closedBall xBar r₀, quadMap c L B xTilde = 0 := by
  let T (x : E) := x - A (quadMap c L B x)
  obtain ⟨hq₀, _, hq, hY, hinv, hLip⟩ := quadStep_bounds hr₀ hY₀ hZ₀ hZ₁ hZ₂ hrad
  have hzero (x : E) : T x = x ↔ quadMap c L B x = 0 := by
    simp only [T, sub_eq_self, map_eq_zero_iff A hA]
  obtain ⟨x, hx, hfx, hu⟩ := exists_solution_of_ball_contraction hr₀.le hq₀ hY hinv hLip hq
    (fun x _ => (hzero x).mp) (fun y _ => (hzero y).mpr)
  exact ⟨x, ⟨closedBall_subset_closedBall hinv hx, hfx⟩, fun y ⟨hy, hy0⟩ => hu y hy hy0⟩

end Radii

end RadiiPolynomial
