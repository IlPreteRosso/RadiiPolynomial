import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.BilinearLift
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Completing an algebra in a basis norm

Use the existing weighted ℓ¹ lifts on the coordinates of an algebraic basis.
A linear operator and a product have different extension tests. No multiplication
on the index type is needed. The bounded product is an explicit bilinear map,
so two different tables can use the same underlying series space.

For the weighted linear extension principle see Grilliette, *Scaled-free objects*,
Theorem 3.1.1. The bilinear case uses this principle in each variable.
-/

noncomputable section

namespace RadiiPolynomial.WeightedBasis

open lpOneAlg

section Columns
variable {I : Type*} [DecidableEq I]

/-- Real series on the given weighted set. No multiplication on the indices is used. -/
abbrev Space (w : I → ℝ) [PosWeight w] := lpOneAlg I (WeightedScalar ℝ w)

variable {w : I → ℝ} [PosWeight w]

/-- The coordinate vector with entry one at i, of norm w i. -/
def atom (w : I → ℝ) [PosWeight w] (i : I) : Space w := lpOneAlg.single i (1 : ℝ)

theorem norm_atom (i : I) : ‖atom w i‖ = w i := by
  rw [atom, norm_single, WeightedScalar.fiberTrivialization_weight, norm_one, one_mul]

theorem dense_span_atom : Dense (Submodule.span ℝ (Set.range (atom w)) : Set (Space w)) :=
  dense_span_single

section Linear
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : I → Y} {C : ℝ}

/-- Extend an assignment on atoms with a uniform bound relative to their weights. -/
def ofColumns (ha : ∀ i, ‖a i‖ ≤ C * w i) : Space w →L[ℝ] Y :=
  liftCLM a C (fun i => by rw [WeightedScalar.fiberTrivialization_weight]; exact ha i)

@[simp] theorem ofColumns_atom (ha : ∀ i, ‖a i‖ ≤ C * w i) (i : I) :
    ofColumns ha (atom w i) = a i := by
  rw [atom, ofColumns, liftCLM_single, one_smul]

omit [DecidableEq I] in
theorem norm_ofColumns_le (ha : ∀ i, ‖a i‖ ≤ C * w i) (hc : 0 ≤ C) :
    ‖ofColumns ha‖ ≤ C := norm_liftCLM_le a _ hc

omit [CompleteSpace Y] in
/-- Test an operator norm on all individual atoms, without a completeness assumption. -/
theorem norm_le_iff (f : Space w →L[ℝ] Y) {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ i, ‖f (atom w i)‖ ≤ c * w i := by
  constructor
  · intro h i
    simpa only [norm_atom] using f.le_of_opNorm_le h (atom w i)
  intro h
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  exact norm_le_of_cols f (fun i => by rw [WeightedScalar.fiberTrivialization_weight]; exact h i)
end Linear

end Columns

variable {ι A : Type*} [DecidableEq ι] [AddCommGroup A] [Module ℝ A]
  (b : Module.Basis ι ℝ A) (w : ι → ℝ) [PosWeight w]

/-- Send a vector of the algebraic model to its finite coordinates in the completion. -/
def coordinates : A →ₗ[ℝ] Space w := b.constr ℝ (atom w)

theorem coordinates_basis (i : ι) : coordinates b w (b i) = atom w i := by simp [coordinates]

/-- Exact test for extending a linear operation out of the algebraic span. -/
theorem extend_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : A →ₗ[ℝ] Y) {C : ℝ} (hc : 0 ≤ C) :
    (∃! R : Space w →L[ℝ] Y, ‖R‖ ≤ C ∧ ∀ x, R (coordinates b w x) = L x) ↔
    ∀ i, ‖L (b i)‖ ≤ C * w i := by
  constructor
  · rintro ⟨R, ⟨h, r⟩, _⟩ i
    rw [← r, coordinates_basis]
    exact (norm_le_iff R hc).mp h i
  intro h
  have ha : ∀ i, ‖(fun k => L (b k)) i‖ ≤ C * w i := h
  refine ⟨ofColumns ha, ⟨norm_ofColumns_le ha hc, ?_⟩, ?_⟩
  · have eq : (ofColumns ha).toLinearMap.comp (coordinates b w) = L := by
      apply b.ext
      intro i
      change ofColumns ha (coordinates b w (b i)) = _
      rw [coordinates_basis, ofColumns_atom]
    exact LinearMap.congr_fun eq
  · intro R hR
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    rw [ofColumns_atom, ← coordinates_basis b w i, hR.2]

section Ring
variable {P : Type*} [Ring P] [Algebra ℝ P] (a : Module.Basis ι ℝ P)

/-- A bound on the products of basis vectors is necessary and sufficient for a unique
extension of the given multiplication. The product need not be commutative. -/
theorem product_iff {C : ℝ} (hc : 0 ≤ C) :
    (∃! B : Space w →L[ℝ] Space w →L[ℝ] Space w, ‖B‖ ≤ C ∧
      ∀ x y, B (coordinates a w x) (coordinates a w y) = coordinates a w (x*y)) ↔
    ∀ i k, ‖coordinates a w (a i * a k)‖ ≤ C * w i * w k := by
  constructor
  · rintro ⟨B, ⟨h, r⟩, _⟩ i k
    rw [← r, coordinates_basis, coordinates_basis]
    exact (norm_le_iff _ (mul_nonneg hc (PosWeight.weight_pos (w := w) i).le)).mp
      ((norm_le_iff B hc).mp h i) k
  intro h
  let cols (i k : ι) := coordinates a w (a i * a k)
  have bound (i k : ι) : ‖cols i k‖ ≤
      C * FiberTrivialization.weight (E := WeightedScalar ℝ w) i *
        FiberTrivialization.weight (E := WeightedScalar ℝ w) k := by
    simpa only [cols, WeightedScalar.fiberTrivialization_weight] using h i k
  let B : Space w →L[ℝ] Space w →L[ℝ] Space w := liftBilinear cols C hc bound
  have pairs (i k : ι) : B (atom w i) (atom w k) = cols i k :=
    liftBilinear_single _ _ _ _ i k
  refine ⟨B, ⟨norm_liftBilinear_le cols _ hc bound, ?_⟩, ?_⟩
  · intro x y
    have eq : (B.flip (coordinates a w y)).toLinearMap.comp (coordinates a w) =
        (coordinates a w).comp ((LinearMap.mul ℝ P).flip y) := by
      apply a.ext
      intro i
      have row : (B (coordinates a w (a i))).toLinearMap.comp (coordinates a w) =
          (coordinates a w).comp (LinearMap.mul ℝ P (a i)) := by
        apply a.ext
        intro k
        change B (coordinates a w (a i)) (coordinates a w (a k)) = coordinates a w (a i * a k)
        rw [coordinates_basis, coordinates_basis, pairs]
      exact LinearMap.congr_fun row y
    exact LinearMap.congr_fun eq x
  · intro D hD
    apply bilinear_ext
    intro i k
    change D (atom w i) (atom w k) = B (atom w i) (atom w k)
    rw [pairs, ← coordinates_basis a w i, ← coordinates_basis a w k, hD.2]

variable {B : Space w →L[ℝ] Space w →L[ℝ] Space w}

/-- The unit and associativity pass from the algebraic source to all series by density. -/
theorem product_laws (agree : ∀ x y, B (coordinates a w x) (coordinates a w y) = coordinates a w (x*y)) :
    (∀ x, B (coordinates a w 1) x = x) ∧ (∀ x, B x (coordinates a w 1) = x) ∧
    (∀ x y z, B (B x y) z = B x (B y z)) := by
  have left : B (coordinates a w 1) = ContinuousLinearMap.id ℝ (Space w) := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    rw [← coordinates_basis a w i, agree, one_mul]; rfl
  have right : B.flip (coordinates a w 1) = ContinuousLinearMap.id ℝ (Space w) := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    rw [ContinuousLinearMap.flip_apply, ← coordinates_basis a w i, agree, mul_one]; rfl
  refine ⟨DFunLike.congr_fun left, DFunLike.congr_fun right, ?_⟩
  intro x y z
  have ex : (B.flip z).comp (B.flip y) = B.flip (B y z) := by
    apply ContinuousLinearMap.ext_on dense_span_atom
    rintro _ ⟨i, rfl⟩
    have ey : (B.flip z).comp (B (atom w i)) = (B (atom w i)).comp (B.flip z) := by
      apply ContinuousLinearMap.ext_on dense_span_atom
      rintro _ ⟨k, rfl⟩
      have ez : B (B (atom w i) (atom w k)) = (B (atom w i)).comp (B (atom w k)) := by
        apply ContinuousLinearMap.ext_on dense_span_atom
        rintro _ ⟨l, rfl⟩
        rw [ContinuousLinearMap.comp_apply, ← coordinates_basis a w i, ← coordinates_basis a w k,
          ← coordinates_basis a w l,
          agree, agree, agree, agree, mul_assoc]
      exact DFunLike.congr_fun ez z
    exact DFunLike.congr_fun ey y
  exact DFunLike.congr_fun ex x

end Ring

end RadiiPolynomial.WeightedBasis
