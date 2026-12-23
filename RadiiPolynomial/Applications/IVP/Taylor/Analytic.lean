import RadiiPolynomial.Analysis.Calculus.ODEUniqueness
import RadiiPolynomial.Applications.IVP.Taylor.Trajectory
import RadiiPolynomial.Applications.IVP.Taylor.Standard
import RadiiPolynomial.Applications.IVP.Taylor.Polynomial

/-!
# Taylor solution faces: from a `TaylorData` certificate to the analytic solution

Combines `TaylorData.ivpCoeffs_zero_of_G_zero` (sequence-space F-zero bridge)
with `analytic_solution_unique` (function-space uniqueness via Picard-Lindelöf)
to give the full existence + uniqueness statement on `(-ν, ν)`.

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
- `TaylorData.x_analytic_isBallSolution`: existence half — `x_analytic`
  satisfies `IsBallSolution`.
- `TaylorData.analytic_eq_canonical`: pinning — any ball solution equals
  `x_analytic` on the interval.
- `TaylorData.analytic_existsUnique`: existence + uniqueness packaged
  ("∃ unique modulo `Set.EqOn (Ioo)`" — strict `∃!` over `ℝ → Fin L → ℝ`
  doesn't hold because candidates can differ outside the interval).
  These two still ask the competitor to stay in the ball; `IsBallSolution.eqOn` does not.

Use `x_analytic_isBallSolution_of_rows` when the certificate already exposes
the raw equations. The returned-zero faces use a strict finite defect to
obtain those rows; the versions for a polynomial system supply its
coefficient interpretation. These theorems consume the selected root and
leave selection to its certificate.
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

namespace IVP.TaylorData

variable {ν : PosReal} {L N : ℕ} [NeZero L] (d : TaylorData ν L N)

/-! ## Lower-level wrapper (takes the `IsBallSolution` fields separately) -/

/-- Pinning at the field level: a solution `g` with the three `IsBallSolution` fields given
separately agrees with `x_analytic xTilde` on `(-ν, ν)`. The bridge `h_phi_eq` forces
`φ = banachField φ_cpoly`, so the coefficient zero of `G` is a zero of the `banachField`
residual and `analytic_solution_unique` applies with `R = ‖d.abar‖ + r₀`. Used by the
predicate-based theorems below. -/
theorem analytic_uniqueness_wrapper
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (φ_cpoly : Fin L → CompPoly L)
    (h_phi_eq : ∀ a l, banachField φ_cpoly a l = φ a l)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G φ x₀ xTilde = 0)
    (g : ℝ → Fin L → ℝ)
    (hg_init : g 0 = x₀)
    (hg_in_R : ∀ t ∈ Set.Ioo (-(ν : ℝ)) ν,
      g t ∈ Metric.closedBall (0 : Fin L → ℝ) (‖(d.abar : XL1 ν L)‖ + r₀))
    (hg_solves : ∀ t ∈ Set.Ioo (-(ν : ℝ)) ν,
      HasDerivAt g (vectorField φ_cpoly (g t)) t) :
    Set.EqOn g (IVP.x_analytic xTilde) (Set.Ioo (-(ν : ℝ)) ν) := by
  obtain rfl : banachField φ_cpoly = φ := funext fun a => funext (h_phi_eq a)
  exact analytic_solution_unique φ_cpoly x₀ xTilde
    (d.ivpCoeffs_zero_of_G_zero _ x₀ h_defect_lt_one hG)
    (fun t ht => closedBall_subset_closedBall (norm_le_of_mem_closedBall hxTilde_ball)
      (IVP.eval_traj_in_closedBall xTilde (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)))
    g hg_in_R hg_init hg_solves

/-! ## Predicate-based theorems -/

/-- **Existence**: `x_analytic xTilde` satisfies `IsBallSolution` on `(-ν, ν)` with
trajectory bound `R = ‖d.abar‖ + r₀` (the ball bound is `norm_le_of_mem_closedBall`). -/
theorem x_analytic_isBallSolution
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (φ_cpoly : Fin L → CompPoly L)
    (h_phi_eq : ∀ a l, banachField φ_cpoly a l = φ a l)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G φ x₀ xTilde = 0) :
    IVP.IsBallSolution (ν := ν) φ_cpoly x₀
      (‖(d.abar : XL1 ν L)‖ + r₀) (IVP.x_analytic xTilde) := by
  obtain rfl : banachField φ_cpoly = φ := funext fun a => funext (h_phi_eq a)
  exact IVP.x_analytic_isBallSolution_of_rows φ_cpoly x₀
    (norm_le_of_mem_closedBall hxTilde_ball)
    (d.ivpCoeffs_zero_of_G_zero _ x₀ h_defect_lt_one hG)


/-- **Pinning**: any ball solution (`IsBallSolution`) agrees with `x_analytic xTilde` on
`(-ν, ν)`. -/
theorem analytic_eq_canonical
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (φ_cpoly : Fin L → CompPoly L)
    (h_phi_eq : ∀ a l, banachField φ_cpoly a l = φ a l)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G φ x₀ xTilde = 0)
    (g : ℝ → Fin L → ℝ)
    (hg : IVP.IsBallSolution (ν := ν) φ_cpoly x₀
      (‖(d.abar : XL1 ν L)‖ + r₀) g) :
    Set.EqOn g (IVP.x_analytic xTilde) (Set.Ioo (-(ν : ℝ)) ν) :=
  (d.x_analytic_isBallSolution φ x₀ φ_cpoly h_phi_eq h_defect_lt_one
    xTilde hxTilde_ball hG).eqOn hg.init hg.solves


/-- **Existence + uniqueness on `(-ν, ν)`**. The `∃` paired with the
universal-uniqueness clause is the standard "∃! modulo `Set.EqOn`" pattern;
strict `∃!` over `ℝ → Fin L → ℝ` does not hold because candidates can differ
outside the interval. -/
theorem analytic_existsUnique
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (φ_cpoly : Fin L → CompPoly L)
    (h_phi_eq : ∀ a l, banachField φ_cpoly a l = φ a l)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G φ x₀ xTilde = 0) :
    ∃ u : ℝ → Fin L → ℝ,
      IVP.IsBallSolution (ν := ν) φ_cpoly x₀
        (‖(d.abar : XL1 ν L)‖ + r₀) u ∧
      ∀ v : ℝ → Fin L → ℝ,
        IVP.IsBallSolution (ν := ν) φ_cpoly x₀
          (‖(d.abar : XL1 ν L)‖ + r₀) v →
        Set.EqOn v u (Set.Ioo (-(ν : ℝ)) ν) := by
  have hu := d.x_analytic_isBallSolution φ x₀ φ_cpoly h_phi_eq h_defect_lt_one
    xTilde hxTilde_ball hG
  exact ⟨IVP.x_analytic xTilde, hu, fun _ hv => hu.eqOn hv.init hv.solves⟩

/-! ## Certificate faces

The three predicate-based theorems above accept any coefficient nonlinearity `φ` that
agrees with `banachField φ_cpoly`. When the certificate is written from the syntax alone,
`φ` *is* `banachField φ_cpoly` and the bridge hypothesis is `rfl`; these specializations
drop both from the call, which is what makes the per-example `Analytic.lean` files
carry no structural obligation at all. -/

/-- `x_analytic_isBallSolution` with the coefficient nonlinearity taken from the
syntax. -/
theorem x_analytic_isBallSolution_of_compPoly
    (φ_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G (banachField φ_cpoly) x₀ xTilde = 0) :
    IVP.IsBallSolution (ν := ν) φ_cpoly x₀
      (‖(d.abar : XL1 ν L)‖ + r₀) (IVP.x_analytic xTilde) :=
  d.x_analytic_isBallSolution (banachField φ_cpoly) x₀ φ_cpoly (fun _ _ => rfl)
    h_defect_lt_one xTilde hxTilde_ball hG

/-- `analytic_eq_canonical` with the coefficient nonlinearity taken from the syntax. -/
theorem analytic_eq_canonical_of_compPoly
    (φ_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G (banachField φ_cpoly) x₀ xTilde = 0)
    (g : ℝ → Fin L → ℝ)
    (hg : IVP.IsBallSolution (ν := ν) φ_cpoly x₀
      (‖(d.abar : XL1 ν L)‖ + r₀) g) :
    Set.EqOn g (IVP.x_analytic xTilde) (Set.Ioo (-(ν : ℝ)) ν) :=
  d.analytic_eq_canonical (banachField φ_cpoly) x₀ φ_cpoly (fun _ _ => rfl)
    h_defect_lt_one xTilde hxTilde_ball hG g hg


/-- `analytic_existsUnique` with the coefficient nonlinearity taken from the syntax:
the whole function-space endpoint from one polynomial system, a certified zero, and the
finite-defect contraction. -/
theorem analytic_existsUnique_of_compPoly
    (φ_cpoly : Fin L → CompPoly L) (x₀ : Fin L → ℝ)
    (h_defect_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {r₀ : ℝ}
    (xTilde : XL1 ν L)
    (hxTilde_ball : xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀)
    (hG : d.G (banachField φ_cpoly) x₀ xTilde = 0) :
    ∃ u : ℝ → Fin L → ℝ,
      IVP.IsBallSolution (ν := ν) φ_cpoly x₀
        (‖(d.abar : XL1 ν L)‖ + r₀) u ∧
      ∀ v : ℝ → Fin L → ℝ,
        IVP.IsBallSolution (ν := ν) φ_cpoly x₀
          (‖(d.abar : XL1 ν L)‖ + r₀) v →
        Set.EqOn v u (Set.Ioo (-(ν : ℝ)) ν) :=
  d.analytic_existsUnique (banachField φ_cpoly) x₀ φ_cpoly (fun _ _ => rfl)
    h_defect_lt_one xTilde hxTilde_ball hG

end IVP.TaylorData
