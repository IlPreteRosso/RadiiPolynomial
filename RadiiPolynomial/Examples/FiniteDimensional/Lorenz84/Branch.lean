import RadiiPolynomial.Core
import RadiiPolynomial.Analysis.Calculus.LocalBranch
import RadiiPolynomial.Examples.FiniteDimensional.Lorenz84.Certificate

/-!
# A branch of equilibria of the Lorenz-84 model

`exists_zero` applies the local radii polynomial theorem at one parameter: one equilibrium in the
open ball about the point of the polygon, with invertible derivative, the only one in the closed
ball. `lorenz84_branch` joins these equilibria to one smooth curve over `[0.8, 0.925]` by
`LocalBranch.polygon`. No estimate is made at the two joints `0.85` and `0.89`.
-/

open Metric Set MvPolyBridge MvPolyBridge.CompPoly RadiiPolynomial.Certification.FinitePolynomial
open scoped ContDiff

namespace RadiiPolynomial.Examples.FiniteDimensional.Lorenz84

/-- One nondegenerate equilibrium in the ball at each parameter. -/
theorem exists_zero {k : Fin 3} {l : ℝ} (hl : l ∈ Icc (node k.castSucc) (node k.succ)) :
    ∃ x ∈ ball (centre k l) (rad k), F l x = 0 ∧ (jacCLM field x).IsInvertible ∧
      ∀ y ∈ closedBall (centre k l) (rad k), F l y = 0 → y = x := by
  have hr : 0 < rad k := by fin_cases k <;> norm_num [rad]
  refine radii_polynomial_theorem_of_norm_id_sub_le_local (Z := fun _ => Zcap) hr (Y_le hl)
    (fun x => norm_defect_le hl) (fun x _ => (hasFDerivAt_F l x).hasFDerivWithinAt) ?_
    (injective_left_of_norm_id_sub_comp_lt_one
      ((norm_defect_le hl (mem_closedBall_self hr.le)).trans_lt (by norm_num [Zcap])))
  rw [simpleRadiiPolynomial]
  fin_cases k <;> norm_num [rad, Zcap, Ycap]

private theorem contDiff_F {n : ℕ∞ω} : ContDiff ℝ n (Function.uncurry F) := by
  refine contDiff_pi.2 fun j => ?_
  fin_cases j <;> simp [F, Function.uncurry_def] <;> fun_prop

private theorem line_eq_centre : LocalBranch.line node xbar = centre := by
  funext k l
  rw [LocalBranch.line, centre, AffineMap.lineMap_apply_module', add_comm]

/-- **The branch of equilibria over `[0.8, 0.925]`.** There is one smooth curve `g` of equilibria
of the Lorenz-84 model. At each parameter `l` of the segment `k`, the value `g l` is at distance
less than `rad k` from `centre k l`, the point over `l` of the polygon through the four approximate
equilibria, and it is the only equilibrium at distance at most `rad k` from this point. The three
radii are `0.007`, `0.0042` and `0.0039`, in the maximum norm. -/
theorem lorenz84_branch : ∃ g : ℝ → Fin 3 → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) g (Icc 0.8 0.925) ∧
    ∀ k : Fin 3, ∀ l ∈ Icc (node k.castSucc) (node k.succ),
      F l (g l) = 0 ∧ g l ∈ ball (centre k l) (rad k) ∧
      ∀ y ∈ closedBall (centre k l) (rad k), F l y = 0 → y = g l := by
  have h := LocalBranch.polygon (n := (⊤ : ℕ∞)) (Z := fun l x => F l x = 0) node xbar rad
    node_lt
  rw [line_eq_centre] at h
  refine h fun k l hl => ?_
  obtain ⟨x, hx, hz, hi, hu⟩ := exists_zero hl
  exact ⟨x, hx, hz, hu, .of_isInvertible (by simp) contDiff_F.contDiffAt hz
    (by rwa [(hasFDerivAt_F l x).fderiv])⟩

end RadiiPolynomial.Examples.FiniteDimensional.Lorenz84
