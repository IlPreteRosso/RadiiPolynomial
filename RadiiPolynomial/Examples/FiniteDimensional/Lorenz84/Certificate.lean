import RadiiPolynomial.Examples.FiniteDimensional.Lorenz84.Numbers

/-!
# A branch of equilibria of the Lorenz-84 model: bounds

* `norm_defect_le`: at each point of the tube of the segment `k`, the return matrix of `frame k`
  inverts the derivative of the equation up to `Zcap = 0.55`. The defect is checked once on each
  fixed ball, in exact rational arithmetic, and each tube lies in its ball.
* `Y_le`: the returned residual at `centre k l` is at most `Ycap = 4e-4`, for every parameter `l` of
  the segment. In the position `s ∈ [0, 1]` on the segment each row is a quadratic polynomial.
-/

open Metric Set MvPolyBridge MvPolyBridge.CompPoly RadiiPolynomial.Certification.FinitePolynomial

namespace RadiiPolynomial.Examples.FiniteDimensional.Lorenz84

private theorem Z_checked : ∀ k, (frame k).Z field ≤ Zcap := by decide +kernel

private theorem F_eq (l : ℝ) (x : Fin 3 → ℝ) :
    F l x = (fun j => (field j).evalBanach x) - ![-(l / 4), 0, 0] := by
  ext j
  fin_cases j <;> simp [F, field, CompPoly.evalBanach, smul_eq_mul] <;> ring

/-- The derivative of the equation is the Jacobian of its polynomial syntax. -/
theorem hasFDerivAt_F (l : ℝ) (x : Fin 3 → ℝ) : HasFDerivAt (F l) (jacCLM field x) x := by
  rw [funext (F_eq l)]
  exact (hasFDerivAt_system field x).sub_const _

/-- The parameter values increase. -/
theorem node_lt (k : Fin 3) : node k.castSucc < node k.succ := by
  fin_cases k <;> norm_num [node, Fin.succ, Fin.castSucc]

private theorem exists_affine {k : Fin 3} {l : ℝ} (hl : l ∈ Icc (node k.castSucc) (node k.succ)) :
    ∃ s ∈ Icc (0 : ℝ) 1, l = AffineMap.lineMap (node k.castSucc) (node k.succ) s ∧
      centre k l = AffineMap.lineMap (xbar k.castSucc) (xbar k.succ) s := by
  have h := sub_pos.2 (node_lt k)
  refine ⟨_, ⟨div_nonneg (sub_nonneg.2 hl.1) h.le,
    (div_le_one h).2 (sub_le_sub_right hl.2 _)⟩, ?_, rfl⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, div_mul_cancel₀ _ h.ne', vadd_eq_add,
    sub_add_cancel]

private theorem tube_subset {k : Fin 3} {l : ℝ} (hl : l ∈ Icc (node k.castSucc) (node k.succ)) :
    closedBall (centre k l) (rad k) ⊆ closedBall (frame k).centerR ((frame k).radius : ℝ) := by
  obtain ⟨s, hs, -, hc⟩ := exists_affine hl
  have hmem : centre k l ∈ closedBall (frame k).centerR (((frame k).radius : ℝ) - rad k) := by
    rw [hc]
    refine (convex_closedBall _ _).lineMap_mem ?_ ?_ hs <;>
    · rw [mem_closedBall, dist_pi_le_iff (by fin_cases k <;> norm_num [frame, rad])]
      intro i
      rw [Real.dist_eq, abs_le]
      fin_cases k <;> fin_cases i <;> constructor <;>
        norm_num [frame, rad, xbar, Validation.centerR, Fin.succ, Fin.castSucc]
  exact closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hmem])

/-- The derivative defect on the tube of the segment `k`. -/
theorem norm_defect_le {k : Fin 3} {l : ℝ} (hl : l ∈ Icc (node k.castSucc) (node k.succ))
    {x : Fin 3 → ℝ} (hx : x ∈ closedBall (centre k l) (rad k)) :
    ‖ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - (frame k).returnMap.comp (jacCLM field x)‖ ≤ Zcap :=
  ((frame k).norm_defect_le field (tube_subset hl hx)).trans (by exact_mod_cast Z_checked k)

/-- The returned residual along the segment `k`. -/
theorem Y_le {k : Fin 3} {l : ℝ} (hl : l ∈ Icc (node k.castSucc) (node k.succ)) :
    ‖(frame k).returnMap (F l (centre k l))‖ ≤ (Ycap : ℝ) := by
  obtain ⟨s, ⟨h0, h1⟩, hl, hc⟩ := exists_affine hl
  have h2 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [hc, hl, pi_norm_le_iff_of_nonneg (by norm_num [Ycap])]
  intro i
  rw [Validation.returnMap, matCLM_apply, Fin.sum_univ_three, Real.norm_eq_abs, abs_le]
  fin_cases k <;> fin_cases i <;> constructor <;>
    norm_num [frame, F, xbar, node, Ycap, AffineMap.lineMap_apply, Fin.succ, Fin.castSucc] <;>
    nlinarith [h0, h1, h2, sq_nonneg (2 * s - 1)]

end RadiiPolynomial.Examples.FiniteDimensional.Lorenz84
