import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellOperator
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Pinned

noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- In the orthogonally triangular class used by Eq. (28), surjectivity
already gives injectivity. The finite head is square, and positivity
detects the kernel of the compressed tail. -/
theorem block_injective_of_surjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] [FiniteDimensional ℝ K]
    (B : K →L[ℝ] K) (M : H →L[ℝ] H) (h : Function.Surjective (block K B M))
    (hM : ∀ x : H, K.starProjection x = 0 → x ≠ 0 → 0 < ⟪M x, x⟫) :
    Function.Injective (block K B M) := by
  apply block_injective K B M _ hM
  apply (LinearMap.injective_iff_surjective (f := B.toLinearMap)).2
  intro y
  obtain ⟨x, hx⟩ := h (y : H)
  use K.orthogonalProjectionOnto x
  change B (K.orthogonalProjectionOnto x) = y
  rw [← project_block K B M x, hx, K.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem graphPreconditioner_injective_of_surjective {N : ℕ} {s : ℝ} (hs : s ≠ 0)
    {d : ℝ} (hd : 0 < d) (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1) → ℝ) (hW : tailMass W < W 0)
    (h : Function.Surjective (graphPreconditioner s hd U W)) :
    Function.Injective (graphPreconditioner s hd U W) := by
  have hM : ∀ u : GraphState, (head d (N+1)).starProjection u = 0 → u ≠ 0 →
      0 < ⟪tailMultiplier d W u, u⟫ := by
    intro u _ hne
    have h₀ : 0 < min 1 (W 0-tailMass W) := lt_min (by norm_num) (sub_pos.2 hW)
    exact (mul_pos h₀ (pow_pos (norm_pos_iff.2 hne) 2)).trans_le
      (evenMultiplier_lower (tailWeight d W) (tailWeight_measurable d W) (tailWeight_even d W)
        (tailBound W) (tailWeight_bounded d W) (tailWeight_positive_lower d W) u)
  have hB : Function.Surjective (cellOperator hd U W) := by
    intro y
    obtain ⟨x,hx⟩ := h (s • realPlancherel y)
    change s • realPlancherel (cellOperator hd U W (realPlancherel.symm x)) =
      s • realPlancherel y at hx
    exact ⟨realPlancherel.symm x, realPlancherel.injective ((smul_right_injective _ hs) hx)⟩
  have hi : Function.Injective (cellOperator hd U W) :=
    block_injective_of_surjective _ _ _ hB hM
  intro x y hxy
  change s • (realPlancherel (cellOperator hd U W (realPlancherel.symm x))) =
    s • (realPlancherel (cellOperator hd U W (realPlancherel.symm y))) at hxy
  exact realPlancherel.symm.injective (hi (realPlancherel.injective ((smul_right_injective _ hs) hxy)))

/-- Alternatively, the already required global derivative defect supplies
surjectivity, so it can discharge zero detection without a separate
finite defect estimate. -/
theorem graphPreconditioner_injective_of_global_defect {N : ℕ} {s : ℝ} (hs : s ≠ 0)
    {d : ℝ} (hd : 0 < d) (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1) → ℝ) (hW : tailMass W < W 0)
    (D : GraphState →L[ℝ] GraphState)
    (h : ‖ContinuousLinearMap.id ℝ GraphState - (graphPreconditioner s hd U W).comp D‖ < 1) :
    Function.Injective (graphPreconditioner s hd U W) := by
  let A := graphPreconditioner s hd U W
  obtain ⟨J,hJ,_⟩ := RadiiPolynomial.invertible_comp_form h
  apply graphPreconditioner_injective_of_surjective hs hd U W hW
  intro y
  refine ⟨D (J y), ?_⟩
  exact congrArg (fun L : GraphState →L[ℝ] GraphState => L y) hJ

theorem gravity_detects_of_global_defect (D : GraphState →L[ℝ] GraphState)
    (h : ‖ContinuousLinearMap.id ℝ GraphState - gravityPreconditioner.comp D‖ < 1) :
    Function.Injective gravityPreconditioner :=
  graphPreconditioner_injective_of_global_defect (by norm_num)
    (by change (0 : ℝ) < 50; norm_num) gravityMatrix (fun i => (gravityTail i : ℝ))
    (by simp only [gravity_tail_positive]) D h

theorem capillary_detects_of_global_defect (D : GraphState →L[ℝ] GraphState)
    (h : ‖ContinuousLinearMap.id ℝ GraphState - capillaryPreconditioner.comp D‖ < 1) :
    Function.Injective capillaryPreconditioner :=
  graphPreconditioner_injective_of_global_defect (by norm_num)
    (by change (0 : ℝ) < 100; norm_num) capillaryMatrix (fun i => (capillaryTail i : ℝ))
    (by simp only [capillary_tail_positive]) D h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
