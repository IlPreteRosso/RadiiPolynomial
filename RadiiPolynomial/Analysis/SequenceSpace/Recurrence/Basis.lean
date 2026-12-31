import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Product

/-!
# Agreement with algebraic coordinates

When the caller already has a basis of a real algebra, checking its unit
and generator row identifies every finite product. The bounded extension
constructed by the recurrence therefore agrees with that algebra.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence

open WeightedBasis

variable {P : Type*} [Ring P] [Algebra ℝ P]
  (b : Module.Basis ℕ ℝ P) {w : ℕ → ℝ} [PosWeight w] {c : ℕ → ℝ}
  (b0 : b 0 = 1)
  (step : ∀ n, b 1 * b n = (1-c n) • b (n+1) + c n • b (n-1))

include b0 step in
/-- The product built from one multiplication row agrees with an independently
given algebra on all finite data. There is no linearization table in the input. -/
theorem IsProduct.agrees_on_coordinates {B : Space w →L[ℝ] Space w →L[ℝ] Space w} (hb : IsProduct c B)
    (hr : ∀ n, 1 - c n ≠ 0) (x y : P) :
    B (coordinates b w x) (coordinates b w y) = coordinates b w (x*y) := by
  have shift (z : P) : coordinates b w (b 1 * z) = B (atom w 1) (coordinates b w z) := by
    have eq : (coordinates b w).comp (LinearMap.mul ℝ P (b 1)) =
        (B (atom w 1)).toLinearMap.comp (coordinates b w) := by
      apply b.ext
      intro i
      change coordinates b w (b 1 * b i) = B (atom w 1) (coordinates b w (b i))
      rw [step, map_add, map_smul, map_smul, coordinates_basis, coordinates_basis, coordinates_basis, hb.gen]
      rfl
    exact LinearMap.congr_fun eq z
  have row (m : ℕ) : B (atom w m) (coordinates b w y) = coordinates b w (b m*y) := by
    apply eq_of_recurrence hr (fun n => B (atom w n) (coordinates b w y))
      (fun n => coordinates b w (b n * y)) (B (atom w 1)) _ _ _ m
    · rw [hb.unit, b0, one_mul]
    · intro n
      have h := (hb.assoc (atom w 1) (atom w n) (coordinates b w y)).symm
      rw [hb.gen, generatorColumn, map_add, map_smul, map_smul] at h
      exact h.symm
    · intro n
      rw [← shift, ← mul_assoc, step, add_mul, smul_mul_assoc, smul_mul_assoc,
        map_add (coordinates b w), map_smul (coordinates b w), map_smul (coordinates b w)]
  have eq : (B.flip (coordinates b w y)).toLinearMap.comp (coordinates b w) =
      (coordinates b w).comp ((LinearMap.mul ℝ P).flip y) := by
    apply b.ext
    intro i
    change B (coordinates b w (b i)) (coordinates b w y) = coordinates b w (b i*y)
    rw [coordinates_basis, row]
  exact LinearMap.congr_fun eq x

include b0 step in
/-- A generator law suffices to discharge the pairwise product test of
WeightedBasis.product_iff. No product coefficients are required. -/
theorem existsUnique_extension (h0 : c 0 = 0) (mono : Monotone c) (hh : ∀ n, c n ≤ 1/2)
    (hw : Monotone w) (hm : ∀ i k, w (i+k) ≤ w i * w k) :
    ∃! B : Space w →L[ℝ] Space w →L[ℝ] Space w, ‖B‖ ≤ 1 ∧
      ∀ x y, B (coordinates b w x) (coordinates b w y) = coordinates b w (x*y) := by
  obtain ⟨B, hB, _, _, pr, _⟩ := exists_product c h0 mono hh hw hm
  have agree := hB.agrees_on_coordinates b b0 step (fun n => by linarith [hh n])
  refine ⟨B, ⟨pr, agree⟩, ?_⟩
  intro D hD
  apply lpOneAlg.bilinear_ext
  intro i k
  change D (atom w i) (atom w k) = B (atom w i) (atom w k)
  rw [← coordinates_basis b w i, ← coordinates_basis b w k, agree, hD.2]

end RadiiPolynomial.Recurrence
