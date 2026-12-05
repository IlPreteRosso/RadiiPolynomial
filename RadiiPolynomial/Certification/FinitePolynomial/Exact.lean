import RadiiPolynomial.Algebra.Polynomial.CompPoly.System
import RadiiPolynomial.Applications.FiniteDimensional.NewtonData
import RadiiPolynomial.Applications.FiniteDimensional.Face
import RadiiPolynomial.Core.Transport
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Derivative
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Bounds

import RadiiPolynomial.Certification.Rational.NewtonBounds

/-! # Finite polynomial systems with a rational Newton proposal

The polynomial system is reusable exact syntax. A proposal supplies its
rational centre and return matrix. At each radius the library computes the
residual, signed Jacobian defect, and derivative variation. A passing scalar
margin suffices for the enclosure in any supported coordinate algebra.
-/
open scoped BigOperators
open Metric
open MvPolyBridge MvPolyBridge.CompPoly

namespace RadiiPolynomial

/-- The actual equation and Newton proposal at a requested radius. There are
no user-supplied derivative or cost fields. -/
structure FinitePolynomialTest (n : ℕ) where
  P : Fin n → CompPoly n
  candidate : FiniteNewton n
  r₀ : ℚ

namespace FinitePolynomialTest

section Rational
variable {n : ℕ} (d : FinitePolynomialTest n)

/-- Rational Jacobian at `x̄`. -/
def jacQ : Matrix (Fin n) (Fin n) ℚ := fun j k => evalQ ((d.P j).pderiv k) d.candidate.center

/-- Centred `Z₂` row sum: `∑ₖ ∑ⱼ |Aᵢⱼ| · anchoredBound x̄ r₀ (∂ₖPⱼ)`. -/
def z2RowC (i : Fin n) : ℚ :=
  ∑ k, ∑ j, |d.candidate.inverse i j| * anchoredBound d.candidate.center d.r₀ ((d.P j).pderiv k)


def bounds : NewtonBoundsQ :=
  ⟨FiniteNewton.rowMax (fun i => |∑ j, d.candidate.inverse i j * evalQ (d.P j) d.candidate.center|),
   FiniteNewton.rowMax (fun i => ∑ k, |(1 - d.candidate.inverse * d.jacQ) i k|), 0, FiniteNewton.rowMax d.z2RowC⟩

abbrev Accepts : Prop := d.bounds.Accepts d.r₀

end Rational
section Semantic

variable (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R] {n : ℕ} (d : FinitePolynomialTest n)

/-- The field `f(u)ᵢ = Pᵢ(u)` on `R^n`. -/
noncomputable def field (u : Fin n → R) : Fin n → R := fun i => (d.P i).evalBanach u

/-- `x̄` embedded in `R^n`. -/
noncomputable def xBarR : Fin n → R := fun i => ratMap R (d.candidate.center i)

/-- `A` embedded in `R`. -/
noncomputable def AR : Matrix (Fin n) (Fin n) R := d.candidate.inverse.map (ratMap R)

/-- The syntactic Jacobian at `x : R^n`. -/
noncomputable def JR (x : Fin n → R) : Matrix (Fin n) (Fin n) R := jacobian d.P x

theorem hasFDerivAt_field (x : Fin n → R) : HasFDerivAt (d.field R) (jacCLM d.P x) x :=
  hasFDerivAt_system d.P x

theorem jacCLM_apply' (x h : Fin n → R) (i : Fin n) :
    jacCLM d.P x h i = ∑ k, d.JR R x i k * h k :=
  jacCLM_apply d.P x h i

theorem evalBanach_xBarR (p : CompPoly n) :
    p.evalBanach (d.xBarR R) = ratMap R (evalQ p d.candidate.center) :=
  evalBanach_ratMap p d.candidate.center

theorem AR_mul_field_xBarR (i : Fin n) :
    ∑ j, d.AR R i j * d.field R (d.xBarR R) j =
      ratMap R (∑ j, d.candidate.inverse i j * evalQ (d.P j) d.candidate.center) := by
  simp only [AR, field, Matrix.map_apply, evalBanach_xBarR, map_sum, map_mul]

theorem JR_xBarR : d.JR R (d.xBarR R) = d.jacQ.map (ratMap R) := by
  ext j k
  simp only [JR, jacobian, jacQ, Matrix.of_apply, Matrix.map_apply, evalBanach_xBarR]

theorem one_sub_AR_mul_JR :
    1 - d.AR R * d.JR R (d.xBarR R) = (1 - d.candidate.inverse * d.jacQ).map (ratMap R) := by
  rw [JR_xBarR, AR, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, map_sub, map_one, map_mul]

/-- `Y₀` row-sum clause over `R` with `‖1‖ ≤ u` from its exact rational form, the absolute row
values scaled by `u`. -/
theorem rowSumY_of_le_of_norm_one_le {u : ℚ} (hu : ‖(1 : R)‖ ≤ u) {Y₀ : ℚ}
    (hY : ∀ i, |∑ j, d.candidate.inverse i j * evalQ (d.P j) d.candidate.center| * u ≤ Y₀) :
    ∀ i, ‖∑ j, d.AR R i j * d.field R (d.xBarR R) j‖ ≤ (Y₀ : ℝ) := fun i => by
  rw [AR_mul_field_xBarR]
  exact (norm_ratMap_le hu _).trans (by exact_mod_cast hY i)

/-- `Z₀` row-sum clause over `R` with `‖1‖ ≤ u` from its exact rational form, the absolute row
sums scaled by `u`. -/
theorem rowSumZ₀_of_le_of_norm_one_le {u : ℚ} (hu : ‖(1 : R)‖ ≤ u) {Z₀ : ℚ}
    (hZ₀ : ∀ i, (∑ k, |(1 - d.candidate.inverse * d.jacQ) i k|) * u ≤ Z₀) :
    ∀ i, ∑ k, ‖(1 - d.AR R * d.JR R (d.xBarR R)) i k‖ ≤ (Z₀ : ℝ) := fun i => by
  rw [one_sub_AR_mul_JR]
  simp only [Matrix.map_apply]
  refine (Finset.sum_le_sum fun k _ => norm_ratMap_le hu _).trans ?_
  rw [← Finset.sum_mul]
  exact_mod_cast hZ₀ i

/-- `Z₂` row-sum clause on the ball over `R` with `‖1‖ ≤ u`, from the unit-norm anchored row
sums `∑ₖ ∑ⱼ |Aᵢⱼ| u · anchoredBoundU x̄ r₀ u (∂ₖPⱼ)`. The constants of the formal partials
`∂ₖPⱼ`, the constants `C 1` that differentiation creates among them, are read with the unit
norm `u`. -/
theorem rowSumZ₂_of_anchored_of_norm_one_le {u : ℚ} (hu : ‖(1 : R)‖ ≤ u) {Z₂ : ℚ}
    (hr : 0 < d.r₀)
    (hZ₂ : ∀ i, ∑ k, ∑ j, |d.candidate.inverse i j| * u * anchoredBoundU d.candidate.center d.r₀ u ((d.P j).pderiv k) ≤ Z₂) :
    ∀ c ∈ closedBall (d.xBarR R) (d.r₀ : ℝ), ∀ i,
      ∑ k, ‖(d.AR R * (d.JR R c - d.JR R (d.xBarR R))) i k‖ ≤ (Z₂ : ℝ) * d.r₀ := by
  intro c hc i
  have hr0 : (0 : ℝ) ≤ d.r₀ := by exact_mod_cast hr.le
  have hu0 : (0 : ℚ) ≤ u := by exact_mod_cast (norm_nonneg _).trans hu
  have hcx : ‖c - d.xBarR R‖ ≤ d.r₀ := by rwa [mem_closedBall, dist_eq_norm] at hc
  have hLip : ∀ j k, ‖((d.P j).pderiv k).evalBanach c -
      ((d.P j).pderiv k).evalBanach (d.xBarR R)‖ ≤
        (anchoredBoundU d.candidate.center d.r₀ u ((d.P j).pderiv k) : ℝ) * d.r₀ := fun j k =>
    (norm_evalBanach_sub_center_le_of_norm_one_le _ d.candidate.center d.r₀ u c hu hcx).trans
      (mul_le_mul_of_nonneg_left hcx (by exact_mod_cast anchoredBoundU_nonneg _ hr.le hu0 _))
  have hsum : ∀ k, ‖(d.AR R * (d.JR R c - d.JR R (d.xBarR R))) i k‖ ≤
      (∑ j, |(d.candidate.inverse i j : ℝ)| * u *
        (anchoredBoundU d.candidate.center d.r₀ u ((d.P j).pderiv k) : ℝ)) * d.r₀ := by
    intro k
    simp only [AR, JR, jacobian, Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.of_apply]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (norm_ratMap_le hu _) (hLip j k) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (by exact_mod_cast hu0))
  refine (Finset.sum_le_sum fun k _ => hsum k).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr0
  exact_mod_cast hZ₂ i

variable [NormOneClass R]

/-- `Y₀` row-sum clause over `R` from its exact rational form. -/
theorem rowSumY_of_le {Y₀ : ℚ} (hY : ∀ i, |∑ j, d.candidate.inverse i j * evalQ (d.P j) d.candidate.center| ≤ Y₀) :
    ∀ i, ‖∑ j, d.AR R i j * d.field R (d.xBarR R) j‖ ≤ (Y₀ : ℝ) :=
  d.rowSumY_of_le_of_norm_one_le R (u := 1) (by rw [norm_one, Rat.cast_one])
    fun i => (mul_one _).trans_le (hY i)

/-- `Z₀` row-sum clause over `R` from its exact rational form. -/
theorem rowSumZ₀_of_le {Z₀ : ℚ} (hZ₀ : ∀ i, ∑ k, |(1 - d.candidate.inverse * d.jacQ) i k| ≤ Z₀) :
    ∀ i, ∑ k, ‖(1 - d.AR R * d.JR R (d.xBarR R)) i k‖ ≤ (Z₀ : ℝ) :=
  d.rowSumZ₀_of_le_of_norm_one_le R (u := 1) (by rw [norm_one, Rat.cast_one])
    fun i => (mul_one _).trans_le (hZ₀ i)

/-- `Z₂` row-sum clause on the ball from the centred (anchored) row sums. -/
theorem rowSumZ₂_of_anchored {Z₂ : ℚ} (hr : 0 < d.r₀) (hZ₂ : ∀ i, d.z2RowC i ≤ Z₂) :
    ∀ c ∈ closedBall (d.xBarR R) (d.r₀ : ℝ), ∀ i,
      ∑ k, ‖(d.AR R * (d.JR R c - d.JR R (d.xBarR R))) i k‖ ≤ (Z₂ : ℝ) * d.r₀ :=
  d.rowSumZ₂_of_anchored_of_norm_one_le R (u := 1) (by rw [norm_one, Rat.cast_one]) hr
    fun i => by simpa only [mul_one, anchoredBoundU_one, z2RowC] using hZ₂ i

variable [FiniteDimensional ℝ R]

/-- **Override slot**, enclosure form: user-supplied `Y₀ Z₀ Z₂ : ℚ` with proofs. -/
theorem enclosure_of_bounds [NeZero n] (Y₀ Z₀ Z₂ : ℚ) (hr : 0 < d.r₀)
    (hY : ∀ i, |∑ j, d.candidate.inverse i j * evalQ (d.P j) d.candidate.center| ≤ Y₀)
    (hZ₀ : ∀ i, ∑ k, |(1 - d.candidate.inverse * d.jacQ) i k| ≤ Z₀)
    (hZ₂ : ∀ c ∈ closedBall (d.xBarR R) (d.r₀ : ℝ), ∀ i,
      ∑ k, ‖(d.AR R * (d.JR R c - d.JR R (d.xBarR R))) i k‖ ≤ (Z₂ : ℝ) * d.r₀)
    (hp : Z₂ * d.r₀ ^ 2 - (1 - Z₀) * d.r₀ + Y₀ < 0) :
    Enclosure (d.field R) (jacCLM d.P) (matCLM (d.AR R)) (d.xBarR R) d.r₀ :=
  enclosure_of_rowSum (fun x _ => (d.hasFDerivAt_field R x).hasFDerivWithinAt)
    (fun x _ => d.jacCLM_apply' R x) (by exact_mod_cast hr) (d.rowSumY_of_le R hY)
    (d.rowSumZ₀_of_le R hZ₀) hZ₂ (by simp only [radiiPolynomial]; exact_mod_cast hp)



/-- The row bounds follow from their computed maxima. The client verifies
only that the resulting rational test succeeds. -/
theorem enclosure [NeZero n] (h : d.Accepts) :
    Enclosure (d.field R) (jacCLM d.P) (matCLM (d.AR R)) (d.xBarR R) d.r₀ := by
  apply d.enclosure_of_bounds R d.bounds.Y₀ d.bounds.Z₀ d.bounds.Z₂ h.1
  · exact FiniteNewton.le_rowMax _
  · exact FiniteNewton.le_rowMax _
  · exact d.rowSumZ₂_of_anchored R h.1 (FiniteNewton.le_rowMax _)
  · simpa only [NewtonBoundsQ.margin, bounds, sub_zero] using h.2

theorem existsUnique [NeZero n] (h : d.Accepts) :
    ∃! x ∈ closedBall (d.xBarR R) (d.r₀ : ℝ), d.field R x = 0 :=
  (d.enclosure R h).existsUnique

end Semantic
end FinitePolynomialTest
/-- The scalar instance `R^1 ≃ R`, for any coordinate ring `R`: a unique zero of the field in a
closed ball of `R^1` gives a unique zero of `g` in the corresponding closed ball of `R`. -/
theorem FinitePolynomialTest.existsUnique_scalar_of (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R]
    (d : FinitePolynomialTest 1)
    (h : ∃! x ∈ closedBall (d.xBarR R) (d.r₀ : ℝ), d.field R x = 0) {g : R → R}
    (hg : ∀ x, g x = (d.P 0).evalBanach (fun _ => x)) {xBar : R} {r : ℝ}
    (hx : ratMap R (d.candidate.center 0) = xBar) (hr : ((d.r₀ : ℚ) : ℝ) = r) :
    ∃! x ∈ closedBall xBar r, g x = 0 := by
  subst hx hr
  have key := existsUnique_zero_transport (IsometryEquiv.funUnique (Fin 1) R)
    (g := g) (F := d.field R) (fun x => ?_) h
  · simpa [FinitePolynomialTest.xBarR, Fin.default_eq_zero] using key
  · have hx : (fun _ : Fin 1 => x default) = x :=
      funext fun i => by rw [Subsingleton.elim i default]
    rw [IsometryEquiv.funUnique_apply, hg, hx]
    refine ⟨fun h0 => funext fun i => ?_, fun h0 => congrFun h0 0⟩
    rw [Subsingleton.elim i 0]
    exact h0


/-- Scalar realization of the checked finite system at its decoded centre.
Only the identification of the independently named scalar equation is supplied. -/
theorem FinitePolynomialTest.scalar_zero (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [FiniteDimensional ℝ R] (d : FinitePolynomialTest 1) (h : d.Accepts)
    {g : R → R} (hg : ∀ x, g x = (d.P 0).evalBanach (fun _ => x)) :
    ∃! x ∈ closedBall (ratMap R (d.candidate.center 0)) (d.r₀ : ℝ), g x = 0 :=
  d.existsUnique_scalar_of R (d.existsUnique R h) hg rfl rfl

/-- Compile a rational right-hand side into the zero-form checker without
changing the mathematical system or its numerical Newton proposal. -/
def FiniteNewton.forRhs {n : ℕ} (v : FiniteNewton n) (P : Fin n → CompPoly n)
    (b : Fin n → ℚ) (r : ℚ) : FinitePolynomialTest n :=
  ⟨fun i => .sub (P i) (.C (b i)), v, r⟩

/-- Exact singleton input for a system which can also be presented by a box
of right-hand sides. The zero-form computation derives the original equations. -/
theorem FiniteNewton.existsUnique_rhs (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [FiniteDimensional ℝ R] {n : ℕ} [NeZero n]
    (v : FiniteNewton n) (P : Fin n → CompPoly n) (b : Fin n → ℚ) (r : ℚ)
    (h : (v.forRhs P b r).Accepts) :
    ∃! x ∈ closedBall (fun i => ratMap R (v.center i)) (r : ℝ),
      CompPoly.SystemSolves P (fun i => ratMap R (b i)) x := by
  apply (existsUnique_congr ?_).mp ((v.forRhs P b r).existsUnique R h)
  intro x
  apply and_congr_right
  intro _
  constructor
  · intro hz i
    exact sub_eq_zero.mp (congrFun hz i)
  · intro hs
    exact funext fun i => sub_eq_zero.mpr (hs i)

/-- The scalar chart of a one-equation system with a named right-hand side. -/
theorem FiniteNewton.scalar_rhs (R : Type*) [NormedCommRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [FiniteDimensional ℝ R]
    (v : FiniteNewton 1) (P : Fin 1 → CompPoly 1) (b : Fin 1 → ℚ) (r : ℚ)
    (h : (v.forRhs P b r).Accepts) :
    ∃! x ∈ closedBall (ratMap R (v.center 0)) (r : ℝ),
      (P 0).evalBanach (fun _ => x) = ratMap R (b 0) := by
  have hx := (v.forRhs P b r).scalar_zero R h
    (g := fun x => (P 0).evalBanach (fun _ => x) - ratMap R (b 0)) (fun _ => rfl)
  simpa only [FiniteNewton.forRhs, sub_eq_zero] using hx

end RadiiPolynomial
