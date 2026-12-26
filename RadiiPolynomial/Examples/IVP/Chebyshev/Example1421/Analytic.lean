import RadiiPolynomial.Examples.IVP.Chebyshev.Example1421.Certificate
import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial

/-!
# Example 14.2.1 — the certified solution as a function on `[-1, 1]`

Function-space lift of `Certificate.lean`'s `main_theorem`: the unique sequence-space
zero of the preconditioned Chebyshev map becomes the unique solution of

  `u̇ = u² − u`,  `u(−1) = 1/2`

on `[−1, 1]`; its trajectory stays in the certified ball. The vector field is
`IVP.vectorField f_cpoly`, the real right-hand side of the same polynomial syntax the
certificate interprets on coefficients.

The finite defect and inverse tail detect the raw rows, and the negative
storage passes through. Restriction therefore gives a one-sided coefficient
root on the same ball, with zero extension recovering the original witness.
The contractive evaluator at `ν = 2` gives the smaller trajectory radius
`‖ā‖ + r₀`. The radius bounds the certified solution only: every trajectory
with the initial value agrees with it.
`Analyticity.lean` proves analyticity of the same trajectory.
-/

open scoped BigOperators
open Metric Set RadiiPolynomial ChebyshevIVP Example1421 MvPolyBridge

noncomputable section

namespace Example1421.Cert

local notation "ābar" => ChebyshevIVP.ChebyshevData.abar data

/-! ## 1. Trajectory radii -/

/-- The original certified trajectory radius `2(‖ā‖ + r₀)`. -/
abbrev R_traj : ℝ := 2 * (‖ābar‖ + ((r_minus : ℚ) : ℝ))

/-- The improved trajectory radius `‖ā‖ + r₀`. At the example's weight `ν = 2`,
evaluation is contractive despite the doubled positive-mode storage convention. -/
abbrev R_traj_contractive : ℝ := ‖ābar‖ + ((r_minus : ℚ) : ℝ)

private theorem certificate :
    (∃! a ∈ closedBall ābar (r_minus : ℝ), data.G (banachField f_cpoly) p₀ a = 0) ∧
      finiteBlockMatrixNorm ν_val data.defect.finBlock < 1 := by
  with_reducible exact ⟨main_theorem, finite_defect_lt_one⟩

/-- The selected root in one-sided coefficient storage. Its zero extension
satisfies the original ball bound and all the raw Chebyshev rows. -/
def oneSidedRoot := data.certifiedOneSidedRoot (banachField f_cpoly) p₀ certificate

/-- Zero extension recovers the exact coefficient witness chosen by the original certificate. -/
theorem oneSidedRoot_embed_eq :
    oneSidedEmbed oneSidedRoot.val = main_theorem.exists.choose :=
  data.certifiedOneSidedRoot_embed_eq (banachField f_cpoly) p₀ certificate

/-- The original certificate in the one-sided norm, with the same radius and
with raw rows rather than returned rows. -/
theorem oneSided_main_theorem :
    ∃! a : Fin L → l1Weighted ν_val,
      a ∈ closedBall (oneSidedRestrict ābar) ((r_minus : ℚ) : ℝ) ∧
        ∀ l n, chebyshevIvpCoeffs (banachField f_cpoly) p₀ (oneSidedEmbed a) l n = 0 :=
  data.oneSided_existsUnique_of_certified (banachField f_cpoly) p₀ certificate

/-- The T-series of the selected raw root, with the original evaluation normalization. -/
def canonicalTrajectory : ℝ → Fin L → ℝ := x_sol (oneSidedEmbed oneSidedRoot.val)

/-- Reuse the same trajectory at a larger radius, which concerns the certified solution. Every
trajectory with the initial value `1/2` agrees with it. -/
theorem canonical_solution {R : ℝ} (hR : R_traj_contractive ≤ R) :
    IsSolution (IVP.vectorField f_cpoly) p₀ R canonicalTrajectory ∧
      ∀ g : ℝ → Fin L → ℝ, g (-1) = p₀ → ContinuousOn g (Icc (-1 : ℝ) 1) →
        (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g (IVP.vectorField f_cpoly (g t)) (Ici t) t) →
        Set.EqOn g canonicalTrajectory (Icc (-1 : ℝ) 1) :=
  data.physical_of_certified f_cpoly p₀ certificate 1
    (fun t ht => l1Chebyshev.norm_evalAtCLM_le_of_two_le two_le_ν_val t ht)
    (by simpa only [NNReal.coe_one, one_mul] using hR)

/-! ## 2. The main theorems -/

/-- **Example 14.2.1, at the level of functions.** The IVP `u̇ = u² − u`, `u(−1) = 1/2` has
a solution on `[−1, 1]` with trajectory in `closedBall 0 R_traj`, and every trajectory with
the initial value `1/2` agrees with it on `[−1, 1]`.

The coefficient witness is the zero extension of `oneSidedRoot`. -/
theorem main_solution_existsUnique :
    ∃ g : ℝ → Fin L → ℝ, ChebyshevIVP.IsSolution (IVP.vectorField f_cpoly) p₀ R_traj g ∧
      ∀ g' : ℝ → Fin L → ℝ, g' (-1) = p₀ → ContinuousOn g' (Icc (-1 : ℝ) 1) →
        (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g' (IVP.vectorField f_cpoly (g' t)) (Ici t) t) →
        Set.EqOn g' g (Icc (-1 : ℝ) 1) :=
  ⟨canonicalTrajectory, canonical_solution (by
    have h₀ : 0 ≤ R_traj_contractive := add_nonneg (norm_nonneg _) (by norm_num [r_minus])
    change R_traj_contractive ≤ 2 * R_traj_contractive
    linarith)⟩

/-- **Contractive function-space radius.** At `ν = 2`, the same certified zero
produces a solution in the smaller trajectory ball of radius `‖ā‖ + r₀`, and every
trajectory with the initial value `1/2` agrees with it. -/
theorem main_solution_existsUnique_contractive :
    ∃ g : ℝ → Fin L → ℝ,
      ChebyshevIVP.IsSolution (IVP.vectorField f_cpoly) p₀ R_traj_contractive g ∧
      ∀ g' : ℝ → Fin L → ℝ, g' (-1) = p₀ → ContinuousOn g' (Icc (-1 : ℝ) 1) →
        (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g' (IVP.vectorField f_cpoly (g' t)) (Ici t) t) →
        Set.EqOn g' g (Icc (-1 : ℝ) 1) :=
  ⟨canonicalTrajectory, canonical_solution le_rfl⟩

/-! ## 3. Physical enclosure and round trajectory radius -/

/-- At weight two, the error about the stored centre polynomial on the physical interval
is bounded by the certified coefficient radius. -/
theorem canonicalTrajectory_error_le {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin L) :
    |canonicalTrajectory t i - (((data.abar_Q i).getD 0 0 : ℝ) +
      2 * ∑ k ∈ Finset.range N, ((data.abar_Q i).getD (k + 1) 0 : ℝ) *
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t)| ≤ (r_minus : ℝ) := by
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  have hcentre := data.eval_abar_eq_sum i t
  change x_sol ābar t i = _ at hcentre
  simpa only [canonicalTrajectory, oneSidedRoot, hcentre, one_mul] using
    data.abs_x_sol_sub_centre_le_of_certified (banachField f_cpoly) p₀ certificate ht'
      (l1Chebyshev.norm_evalAtCLM_le_of_two_le two_le_ν_val t ht') i

/-- A numerical enclosure of the same selected trajectory. -/
theorem canonicalTrajectory_abs_le {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin L) :
    |canonicalTrajectory t i| ≤ ((39/50 : ℚ) : ℝ) + (r_minus : ℝ) :=
  abs_eval_le_of_mem_ball oneSidedRoot.property.1 (abs_le.mpr ht) i

lemma R_traj_contractive_le_one : R_traj_contractive ≤ 1 :=
  (add_le_add abar_norm_le (le_rfl : (r_minus : ℝ) ≤ (r_minus : ℝ))).trans
    (by norm_num [r_minus])

/-- **Example 14.2.1 at radius `1`.** The contractive evaluation bound at `ν = 2`
gives the round trajectory radius `1` (`R_traj_contractive_le_one`). -/
theorem main_solution_existsUnique_radius_one :
    ∃ g : ℝ → Fin L → ℝ, ChebyshevIVP.IsSolution (IVP.vectorField f_cpoly) p₀ 1 g ∧
      ∀ g' : ℝ → Fin L → ℝ, g' (-1) = p₀ → ContinuousOn g' (Icc (-1 : ℝ) 1) →
        (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g' (IVP.vectorField f_cpoly (g' t)) (Ici t) t) →
        Set.EqOn g' g (Icc (-1 : ℝ) 1) :=
  ⟨canonicalTrajectory, canonical_solution R_traj_contractive_le_one⟩

end Example1421.Cert
