import RadiiPolynomial.Analysis.Calculus.ODEUniqueness
import RadiiPolynomial.Applications.IVP.Taylor.Trajectory
import RadiiPolynomial.Applications.IVP.Taylor.Standard
import RadiiPolynomial.Applications.IVP.Taylor.Polynomial

/-!
# Taylor solution faces: from a `TaylorData` certificate to the analytic solution

Combines `x_analytic_isBallSolution_of_rows` (the raw coefficient equations give a solution)
with `IsBallSolution.eqOn` (function-space uniqueness among all solutions):
together they give existence and uniqueness on `(-ν, ν)`.

## Surface

- `IVP.IsBallSolution φ_cpoly x₀ R g` (`structure`): "g solves the IVP
  `ẋ = vectorField φ_cpoly x, x(0) = x₀` on `(-ν, ν)` with trajectory in
  `closedBall 0 R`." Three fields: `init`, `in_R`, `solves`; none of them asks `g`
  to be analytic (the analytic object is `x_analytic`).
- `IVP.x_analytic xTilde`: canonical analytic solution
  `t ↦ (eval(xTilde l, t))_l`.
- `IVP.IsBallSolution.eqOn`: a ball solution is the only trajectory with its initial
  value on the open interval; the competitor needs the initial value and the equation,
  and no bound.
- `IVP.x_analytic_isBallSolution_of_rows`: existence half — `x_analytic`
  satisfies `IsBallSolution` when the raw coefficient equations hold.

A certificate that exposes a returned zero instead of the raw equations obtains them from
`TaylorData.ivpCoeffs_zero_of_G_zero` under a strict finite defect. These theorems consume the
selected root and leave selection to its certificate.
-/

open Set Metric RadiiPolynomial MvPolyBridge

noncomputable section

namespace IVP

variable {ν : PosReal} {L : ℕ}

/-- `g : ℝ → Fin L → ℝ` is a solution in the closed ball: it solves the polynomial IVP
`ẋ = vectorField φ_cpoly x, x(0) = x₀` on the open interval `(-ν, ν)` (a derivative at
every point there) with trajectory in `closedBall 0 R`. No analyticity is required; the
analytic object is the canonical solution `x_analytic`.

Packaged as a `structure` so callers can write `hg.init`, `hg.in_R`,
`hg.solves` instead of the awkward `hg.1`, `hg.2.1`, `hg.2.2` of a flat
`And` definition. -/
structure IsBallSolution
    (φ_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ) (R : ℝ)
    (g : ℝ → Fin L → ℝ) : Prop where
  /-- `g` satisfies the initial condition at `t = 0`. -/
  init : g 0 = x₀
  /-- The trajectory of `g` stays in `closedBall 0 R` on `(-ν, ν)`. -/
  in_R : ∀ t ∈ Set.Ioo (-(ν : ℝ)) ν, g t ∈ Metric.closedBall (0 : Fin L → ℝ) R
  /-- `g` satisfies the ODE at every `t ∈ (-ν, ν)`. -/
  solves : ∀ t ∈ Set.Ioo (-(ν : ℝ)) ν, HasDerivAt g (vectorField φ_cpoly (g t)) t

/-- The canonical analytic solution `t ↦ (eval(xTilde l, t))_l` for a sequence-
space zero `xTilde`. -/
def x_analytic (xTilde : XL1 ν L) : ℝ → Fin L → ℝ :=
  fun t l => l1Weighted.eval (xTilde l) t

/-- The derivative and initial rows of a Taylor polynomial IVP determine the
physical solution in the original open interval. The radius bound is supplied
on its coefficient witness. -/
theorem x_analytic_isBallSolution_of_rows
    (φ : Fin L → CompPoly L) (x₀ : Fin L → ℝ)
    {a : XL1 ν L} {R : ℝ} (ha : ‖a‖ ≤ R)
    (hrows : ∀ l n, ivpCoeffs (banachField φ) x₀ a l n = 0) :
    IsBallSolution (ν := ν) φ x₀ R (x_analytic a) := by
  have hzero : |(0 : ℝ)| < (ν : ℝ) := by rw [abs_zero]; exact ν.2
  refine ⟨funext (solves_ODE_of_F_zero φ x₀ a hrows hzero).2, ?_, ?_⟩
  · intro t ht
    exact closedBall_subset_closedBall ha (eval_traj_in_closedBall a (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  · intro t ht
    exact hasDerivAt_pi.mpr (solves_ODE_of_F_zero φ x₀ a hrows (abs_lt.mpr ht)).1

/-- A certified ball solution is the only trajectory with its initial value on the open interval.
No bound on the competitor is asked. -/
theorem IsBallSolution.eqOn {φ : Fin L → CompPoly L} {x₀ : Fin L → ℝ} {R : ℝ}
    {g u : ℝ → Fin L → ℝ} (hu : IsBallSolution (ν := ν) φ x₀ R u) (h0 : g 0 = x₀)
    (hg : ∀ t ∈ Ioo (-(ν : ℝ)) ν, HasDerivAt g (vectorField φ (g t)) t) :
    EqOn g u (Ioo (-(ν : ℝ)) ν) := by
  have hν : (0 : ℝ) < ν := ν.2
  have hL := locallyLipschitz_vectorField φ
  have hi : u 0 = g 0 := hu.init.trans h0.symm
  refine fun t ht => Eq.symm ?_
  rcases le_total 0 t with h | h
  · have hs : Icc 0 t ⊆ Ioo (-(ν : ℝ)) ν := Icc_subset_Ioo (neg_neg_of_pos hν) ht.2
    exact eqOn_Icc_of_lipschitzOnWith_nhds (fun s _ => hL (u s))
      (HasDerivAt.continuousOn fun s h => hu.solves s (hs h))
      (HasDerivAt.continuousOn fun s h => hg s (hs h))
      (fun s h => (hu.solves s (hs (Ico_subset_Icc_self h))).hasDerivWithinAt)
      (fun s h => (hg s (hs (Ico_subset_Icc_self h))).hasDerivWithinAt) hi (right_mem_Icc.2 h)
  · have hs : ∀ s ∈ Icc 0 (-t), -s ∈ Ioo (-(ν : ℝ)) ν := fun s h =>
      ⟨by linarith [h.2, ht.1], by linarith [h.1]⟩
    have hr : ∀ w : ℝ → Fin L → ℝ,
        (∀ t ∈ Ioo (-(ν : ℝ)) ν, HasDerivAt w (vectorField φ (w t)) t) → ∀ s ∈ Icc 0 (-t),
          HasDerivAt (fun s => w (-s)) ((-vectorField φ) (w (-s))) s := fun w hw s h => by
      simpa [Function.comp_def] using (hw _ (hs s h)).scomp s (hasDerivAt_neg s)
    simpa using eqOn_Icc_of_lipschitzOnWith_nhds (fun s _ => hL.neg (u (-s)))
      (HasDerivAt.continuousOn (hr u hu.solves)) (HasDerivAt.continuousOn (hr g hg))
      (fun s h => (hr u hu.solves s (Ico_subset_Icc_self h)).hasDerivWithinAt)
      (fun s h => (hr g hg s (Ico_subset_Icc_self h)).hasDerivWithinAt)
      (by simpa using hi) (right_mem_Icc.2 (neg_nonneg.2 h))

end IVP
