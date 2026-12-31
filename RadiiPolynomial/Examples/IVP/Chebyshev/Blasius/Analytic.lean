import RadiiPolynomial.Algebra.Polynomial.CompPoly.Univariate
import RadiiPolynomial.Analysis.Calculus.ODEUniqueness
import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial
import RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.Certificate
import RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.Statement

/-!
# The Blasius approximation of Costin and Tanveer: existence and the three bounds

O. Costin and S. Tanveer, arXiv:1303.1416v1, Proposition 2 (page 4), on `[0, 5/2]`.

* `blasius_approximation`: a solution exists on `[0, 5/2]`, and the printed polynomial `F0`
  approximates it with its first two derivatives within the bounds (14).
* `blasius_every_solution`: every solution on `[0, 5/2]` has these bounds. It follows from the first
  statement, because two solutions agree on the interval.

The certified coefficient zero gives a trajectory `u` in the time `t = 4/5 x - 1`. It is within
`2 r₀` of the centre at every time. The factor `2` bounds the norm of the evaluation at every weight
`ν ≥ 1`; the bound `1` of the library needs `ν ≥ 2`, and the weight here is `13/10`. The centre is
within `3/10^7` of the printed polynomial by `abs_chebSum_sub_evalBanach_le`.
Theorem 1 of the paper on the half line is out of scope.
-/

open MvPolyBridge ChebyshevIVP Set

noncomputable section

namespace RadiiPolynomial.Examples.IVP.Chebyshev.Blasius

/-! ## The solution in the original variable -/

/-- The certified zero in one-sided coefficients. -/
def root := data.certifiedOneSidedRoot (banachField field) (fun l => (initial l : ℝ)) cert

/-- `(F, F', F'')` at the point `x` of `[0, 5/2]`. -/
def u (x : ℝ) : Fin 3 → ℝ := x_sol (oneSidedEmbed root.val) (4 / 5 * x - 1)

private theorem time_mem {x : ℝ} (hx : x ∈ I) : 4 / 5 * x - 1 ∈ Icc (-1 : ℝ) 1 := by
  norm_num [I, xEnd] at hx
  constructor <;> linarith [hx.1, hx.2]

/-- The equation in the original variable, one component at a time. -/
private theorem hasDerivWithinAt_u {x : ℝ} (hx : x ∈ I) (i : Fin 3) :
    HasDerivWithinAt (fun x => u x i) (4 / 5 * IVP.vectorField field (u x) i) I x := by
  have ht : HasDerivWithinAt (fun x : ℝ => 4 / 5 * x - 1) (4 / 5) I x := by
    simpa using (((hasDerivAt_id' x).const_mul (4 / 5 : ℝ)).sub_const 1).hasDerivWithinAt
  exact ((hasDerivWithinAt_eval_of_F_zero (banachField field) (fun l => (initial l : ℝ))
    (oneSidedEmbed root.val) (IVP.vectorField field)
    (fun l t ht => CompPoly.Chebyshev.eval_eval (field l) _ (abs_le.mpr ht)) root.property.2 i
    (time_mem hx)).comp (h := fun x : ℝ => 4 / 5 * x - 1) x ht
    fun _ hy => time_mem hy).congr_deriv (mul_comm _ _)

private theorem u_zero (i : Fin 3) : u 0 i = initial i := by
  simpa [u, x_sol] using eval_neg_one_of_F_zero (banachField field) (fun l => (initial l : ℝ))
    (oneSidedEmbed root.val) root.property.2 i

private theorem isBlasiusSolution_u : IsBlasiusSolution (fun x => u x 0) (fun x => u x 1)
    (fun x => u x 2) (fun x => -(u x 0 * u x 2)) := by
  refine ⟨fun x hx => ⟨?_, ?_, ?_⟩, fun x _ => neg_add_cancel _, ?_, ?_, ?_⟩
  · exact (hasDerivWithinAt_u hx 0).congr_deriv (by
      simp [IVP.vectorField, field, CompPoly.evalBanach]; ring)
  · exact (hasDerivWithinAt_u hx 1).congr_deriv (by
      simp [IVP.vectorField, field, CompPoly.evalBanach]; ring)
  · exact (hasDerivWithinAt_u hx 2).congr_deriv (by
      simp [IVP.vectorField, field, CompPoly.evalBanach]; ring)
  all_goals simp [u_zero, initial]

/-! ## The bounds -/

private theorem F0_eq : F0 = fun x => F0Poly.evalBanach fun _ => x := by
  funext x
  simp [F0, P, F0Poly, CompPoly.evalBanach, List.finRange_succ, Fin.sum_univ_succ]
  ring

private theorem deriv_evalBanach (Q : CompPoly 1) :
    deriv (fun x : ℝ => Q.evalBanach fun _ => x) = fun x => (Q.pderiv 0).evalBanach fun _ => x :=
  funext fun x => by simpa using (CompPoly.hasFDerivAt_evalBanach_one Q x).hasDerivAt.deriv

/-- `F`, `F'` and `F''` are within `33/10^7` of `F0`, `F0'` and `F0''` on `[0, 5/2]`. -/
theorem abs_u_sub_le (i : Fin 3) {x : ℝ} (hx : x ∈ I) :
    |u x i - (F0Jet i).evalBanach fun _ => x| ≤ 33 / 10 ^ 7 := by
  have ht := abs_le.mpr (time_mem hx)
  have h1 : |u x i - chebSum (fun k => (centre i).getD k 0) N (4 / 5 * x - 1)| ≤
      2 * (record.r₀ : ℝ) := by
    have hp (k : ℕ) : (head.abar_Q i).getD k 0 = (centre i).getD k 0 :=
      IVP.HeadData.forChebyshev_abar_Q_getD field centre _ _ _ _ i k
    have hc : x_sol data.abar (4 / 5 * x - 1) i =
        chebSum (fun k => (centre i).getD k 0) N (4 / 5 * x - 1) := by
      simp only [chebSum, ← hp]
      exact data.eval_abar_eq_sum i _
    rw [← hc]
    exact data.abs_x_sol_sub_centre_le_of_certified (banachField field) _ cert ht
      (l1Chebyshev.norm_evalAtCLM_le _ ht) i
  have h2 := (abs_chebSum_sub_evalBanach_le (fun k => (centre i).getD k 0) N (F0Jet i)
    (fun _ => timeRow) (fun _ => 1) ht).trans (Rat.cast_le.2 (centre_check i))
  rw [show chebSum timeRow 1 (4 / 5 * x - 1) = x by norm_num [chebSum, timeRow]; ring] at h2
  have h3 : (record.r₀ : ℝ) ≤ ((15 / 10 ^ 7 : ℚ) : ℝ) := Rat.cast_le.2 checks.2
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  norm_num at h3 ⊢
  linarith

/-- **Proposition 2 of the paper (arXiv:1303.1416v1) on `[0, 5/2]`, existence included.** A solution
of `F''' + F F'' = 0`, `F(0) = F'(0) = 0`, `F''(0) = 1` exists on `[0, 5/2]`, and the printed
polynomial `F0` approximates `F`, `F'` and `F''` within `4e-6`, `4.5e-6` and `3.5e-6`. Theorem 1 of
the paper on the half line is out of scope. -/
theorem blasius_approximation : ∃ F dF ddF dddF : ℝ → ℝ,
    IsBlasiusSolution F dF ddF dddF ∧
    ∀ x ∈ I,
      |F x - F0 x| ≤ (errF : ℝ) ∧
      |dF x - deriv F0 x| ≤ (errDF : ℝ) ∧
      |ddF x - deriv (deriv F0) x| ≤ (errDDF : ℝ) := by
  refine ⟨_, _, _, _, isBlasiusSolution_u, fun x hx => ?_⟩
  rw [F0_eq, deriv_evalBanach, deriv_evalBanach]
  refine ⟨(abs_u_sub_le 0 hx).trans ?_, (abs_u_sub_le 1 hx).trans ?_,
    (abs_u_sub_le 2 hx).trans ?_⟩ <;>
    norm_num [errF, errDF, errDDF]

/-! ## Every solution -/

/-- The field of the equation in the original variable. -/
private def physicalField : Fin 3 → CompPoly 3 :=
  ![.X 1, .X 2, .smul (-1) (.mul (.X 0) (.X 2))]

/-- A solution as a trajectory of the first-order system. -/
private theorem IsBlasiusSolution.trajectory {F dF ddF dddF : ℝ → ℝ}
    (h : IsBlasiusSolution F dF ddF dddF) :
    ContinuousOn (fun x => ![F x, dF x, ddF x]) (Icc 0 (xEnd : ℝ)) ∧
    ∀ t ∈ Ico (0 : ℝ) xEnd, HasDerivWithinAt (fun x => ![F x, dF x, ddF x])
      (IVP.vectorField physicalField ![F t, dF t, ddF t]) (Ici t) t := by
  have key : ∀ x ∈ Icc (0 : ℝ) xEnd, HasDerivWithinAt (fun x => ![F x, dF x, ddF x])
      (IVP.vectorField physicalField ![F x, dF x, ddF x]) (Icc 0 (xEnd : ℝ)) x := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := h.1 x hx
    rw [show dddF x = -(F x * ddF x) by linarith [h.2.1 x hx]] at h2
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [IVP.vectorField, physicalField, CompPoly.evalBanach, I] using h0
    · simpa [IVP.vectorField, physicalField, CompPoly.evalBanach, I] using h1
    · simpa [IVP.vectorField, physicalField, CompPoly.evalBanach, I] using h2
  exact ⟨fun x hx => (key x hx).continuousWithinAt, fun t ht =>
    (key t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))⟩

/-- **The bounds hold for every solution.** Every solution of `F''' + F F'' = 0`,
`F(0) = F'(0) = 0`, `F''(0) = 1` on `[0, 5/2]` has the bounds of `blasius_approximation`, because
two solutions agree on `[0, 5/2]`. Nothing is said about their values outside the interval. -/
theorem blasius_every_solution {F dF ddF dddF : ℝ → ℝ} (h : IsBlasiusSolution F dF ddF dddF) :
    ∀ x ∈ I,
      |F x - F0 x| ≤ (errF : ℝ) ∧
      |dF x - deriv F0 x| ≤ (errDF : ℝ) ∧
      |ddF x - deriv (deriv F0) x| ≤ (errDDF : ℝ) := by
  obtain ⟨G, dG, ddG, dddG, hG, hb⟩ := blasius_approximation
  have e := eqOn_Icc_of_lipschitzOnWith_nhds
    (fun t _ => IVP.locallyLipschitz_vectorField physicalField _)
    h.trajectory.1 hG.trajectory.1 h.trajectory.2 hG.trajectory.2
    (by rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2])
  intro x hx
  have e0 : F x = G x := congrFun (e hx) 0
  have e1 : dF x = dG x := congrFun (e hx) 1
  have e2 : ddF x = ddG x := congrFun (e hx) 2
  rw [e0, e1, e2]
  exact hb x hx

end RadiiPolynomial.Examples.IVP.Chebyshev.Blasius

end
