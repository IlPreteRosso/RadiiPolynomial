import RadiiPolynomial.Applications.IVP.Chebyshev.Trajectory
import RadiiPolynomial.Applications.IVP.Chebyshev.Standard

/-!
# Generic glue: from a `ChebyshevData` certificate to a certified solution on `[-1, 1]`

Combines the sequence-space existence/uniqueness theorem `ChebyshevData.existsUnique`
(a zero of the preconditioned map `G` inside a ball around the numerical candidate) with
the f-F bridge of `Chebyshev/Trajectory.lean` (`solves_ODE_of_F_zero`, `solution_unique`)
into the function-level statement: the IVP `u̇ = f(u)`, `u(-1) = p` has a solution on
`[-1, 1]`, and it is the only one that stays in the trajectory ball.

## Surface

- `ChebyshevIVP.ChebyshevData.chebyshevIvpCoeffs_zero_of_G_zero` — the F-zero bridge:
  `G(a) = 0` forces every coefficient equation `F(a)_{l,k}` to vanish, given that the
  finite defect block has norm `< 1` (which the radii polynomial supplies when `Z₀` bounds
  the finite block: `ChebyshevData.defect_finBlockNorm_lt_one_of_radii`).
  Mirrors `IVP.TaylorData.ivpCoeffs_zero_of_G_zero`.
- `ChebyshevData.oneSidedRootEquiv` — the raw recurrence on zero-extended
  one-sided inputs describes the same roots as the stored returned map. The
  original centre and radius transport since zero extension is isometric.
- `ChebyshevData.certifiedOneSidedRoot` exposes the certificate's selected root in
  one-sided storage, with its ball membership and raw rows.
  `certifiedOneSidedRoot_embed_eq` recovers the selected stored witness by zero extension,
  and `oneSided_existsUnique_of_certified` gives uniqueness in the one-sided coefficient ball.
- `ChebyshevData.eval_abar_eq_sum` reads the centre as a finite Chebyshev polynomial
  directly from the stored rational rows.
- `ChebyshevData.abs_x_sol_sub_centre_le_of_certified` bounds the selected trajectory's
  error about the realized centre by the evaluator bound times the coefficient radius.
- `ChebyshevIVP.IsSolution f p R g` (`structure`) — "`g` solves `u̇ = f(u)`, `u(-1) = p`
  on `[-1, 1]` with trajectory in `closedBall 0 R`". Four fields: `init`, `cont`, `in_R`,
  `solves` (the last is the one-sided `HasDerivWithinAt … (Ici t)` form on `[-1, 1)`, which
  is what Mathlib's endpoint uniqueness theorem consumes).
- `ChebyshevIVP.x_sol xTilde` — the canonical solution `t ↦ (u_{xTilde l}(t))_l` read off a
  sequence-space zero through `l1Chebyshev.eval` (book (14.9)).
- `ChebyshevData.x_sol_isSolution_of_evalBound` / `solution_eq_canonical_of_evalBound` /
  `solution_existsUnique_of_evalBound`.
- The declarations ending in `_of_evalBound` consume a proved uniform bound `C` on the
  existing evaluator. Their radius condition is `C(‖ā‖ + r₀) ≤ R`. For polynomial systems,
  `ChebyshevData.x_sol_isSolution_of_compPoly_of_rows_of_evalBound` realizes a raw root,
  and `IsSolution.eqOn_of_compPoly` compares solutions in the requested ball. At `ν = 2`,
  Example 14.2.1 uses `C = 1` for its selected witness, then compares in the sharper,
  original doubled, and round radius-one balls.

**No analyticity is claimed in this file.** The conclusions are continuity on `[-1, 1]`,
the one-sided derivative on `[-1, 1)` (`IsSolution.solves`), plus uniqueness in the
trajectory ball; continuity of the derivative is not stated. Taylor's `analytic_existsUnique` name is deliberately *not*
mirrored, and the `IsSolution` naming records that no analyticity is claimed.
Analyticity of the canonical solution for `1 < ν` is proved separately, in
`Chebyshev/Analyticity.lean` (`analyticOnNhd_x_sol`), which imports this file.
-/

open RadiiPolynomial Set Metric
open scoped BigOperators

noncomputable section

namespace ChebyshevIVP

variable {ν : PosReal} {L N : ℕ}

/-- `g : ℝ → Fin L → ℝ` solves the IVP `u̇ = f(u)`, `u(-1) = p` on `[-1, 1]` with trajectory
in `closedBall 0 R`.

Packaged as a `structure` so callers write `hg.init`, `hg.cont`, `hg.in_R`, `hg.solves`.
The ODE field is the one-sided form on `[-1, 1)`: the initial time is the *endpoint*
`t = -1`, so the derivative is taken within `Ici t`, exactly the hypothesis shape of
`ODE_solution_unique_of_mem_Icc_right`. -/
structure IsSolution (f : (Fin L → ℝ) → Fin L → ℝ) (p : Fin L → ℝ) (R : ℝ)
    (g : ℝ → Fin L → ℝ) : Prop where
  /-- The initial condition, at the left endpoint `t = -1`. -/
  init : g (-1) = p
  /-- `g` is continuous on `[-1, 1]`. -/
  cont : ContinuousOn g (Icc (-1 : ℝ) 1)
  /-- The trajectory stays in `closedBall 0 R` on `[-1, 1]`. -/
  in_R : ∀ t ∈ Icc (-1 : ℝ) 1, g t ∈ closedBall (0 : Fin L → ℝ) R
  /-- `g` solves the ODE from the right at every `t ∈ [-1, 1)`. -/
  solves : ∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g (f (g t)) (Ici t) t

/-- The canonical solution `t ↦ (u_{xTilde l}(t))_l` attached to a sequence-space zero,
each component read as the T-series of book (14.9) (`l1Chebyshev.eval`). -/
def x_sol [Fact (1 ≤ (ν : ℝ))] (xTilde : XCheb ν L) : ℝ → Fin L → ℝ :=
  fun t l => l1Chebyshev.eval (xTilde l) t

/-- Physical uniqueness on the original closed interval, given two solutions
in the same Lipschitz region. -/
theorem IsSolution.eqOn {f : (Fin L → ℝ) → Fin L → ℝ} {p : Fin L → ℝ} {R : ℝ}
    {g u : ℝ → Fin L → ℝ} (hg : IsSolution f p R g) (hu : IsSolution f p R u)
    {K : NNReal} (hf : LipschitzOnWith K f (closedBall (0 : Fin L → ℝ) R)) :
    EqOn g u (Icc (-1 : ℝ) 1) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => closedBall (0 : Fin L → ℝ) R) (K := K)
    (fun _ _ => hf) hg.cont hg.solves (fun t ht => hg.in_R t (Ico_subset_Icc_self ht))
    hu.cont hu.solves (fun t ht => hu.in_R t (Ico_subset_Icc_self ht)) (hg.init.trans hu.init.symm)

/-- Widen the trajectory bound of an already solved IVP. -/
theorem IsSolution.mono_radius {f : (Fin L → ℝ) → Fin L → ℝ} {p : Fin L → ℝ}
    {R S : ℝ} {u : ℝ → Fin L → ℝ} (hu : IsSolution f p R u) (hRS : R ≤ S) :
    IsSolution f p S u :=
  ⟨hu.init, hu.cont, fun t ht => closedBall_subset_closedBall hRS (hu.in_R t ht), hu.solves⟩

/-- One-sided Chebyshev storage in the bilateral carrier, by zero extension.
The positive-mode normalization used by `x_sol` is left to the evaluator. -/
def oneSidedEmbed (a : Fin L → l1Weighted ν) : Fin L → l1Chebyshev ν :=
  fun l => l1Chebyshev.natEmbed (a l)

/-- Restrict the storage of each component to its nonnegative modes. -/
def oneSidedRestrict (a : Fin L → l1Chebyshev ν) : Fin L → l1Weighted ν :=
  fun l => l1Chebyshev.OneSided.restr (a l)

@[simp]
theorem oneSidedRestrict_embed (a : Fin L → l1Weighted ν) :
    oneSidedRestrict (oneSidedEmbed a) = a := by
  funext l
  apply lpOneAlg.ext_toRealSeq
  funext n
  exact (l1Chebyshev.OneSided.restr_toSeq _ n).trans (l1Chebyshev.natEmbed_toSeq_natCast _ n)

/-- Zero extension preserves the original maximum over component norms. -/
theorem isometry_oneSidedEmbed : Isometry (oneSidedEmbed (ν := ν) (L := L)) :=
  Isometry.piMap (fun _ => l1Chebyshev.natEmbed) fun _ =>
    (AddMonoidHomClass.isometry_iff_norm l1Chebyshev.natEmbed).mpr l1Chebyshev.norm_natEmbed

/-- The exact storage criterion for recovery after restriction and extension. -/
theorem oneSidedEmbed_restrict_iff (a : Fin L → l1Chebyshev ν) :
    oneSidedEmbed (oneSidedRestrict a) = a ↔
      ∀ l n, l1Chebyshev.toSeq (a l) (Int.negSucc n) = 0 := by
  constructor
  · intro h l n
    rw [← h]
    exact l1Chebyshev.natEmbed_toSeq_negSucc _ _
  · intro h
    funext l
    apply l1Chebyshev.ext_natCast_negSucc
    · intro n
      exact (l1Chebyshev.natEmbed_toSeq_natCast _ n).trans (l1Chebyshev.OneSided.restr_toSeq _ n)
    · intro n
      exact (l1Chebyshev.natEmbed_toSeq_negSucc _ n).trans (h l n).symm

namespace ChebyshevData

variable [NeZero L] [Fact (1 ≤ (ν : ℝ))] (d : ChebyshevData ν L N)
  (φ : XCheb ν L → Fin L → l1Chebyshev ν) (p : Fin L → ℝ)

/-! ### The F-zero bridge -/

omit [NeZero L] in
/-- Non-negative modes of `G(a)` are the preconditioned coefficient equations. -/
lemma G_toSeq_natCast (a : XCheb ν L) (l : Fin L) (n : ℕ) :
    l1Chebyshev.toSeq (d.G φ p a l) (↑n : ℤ)
      = d.approxInverse.action (chebyshevIvpCoeffs φ p a) l n := by
  show lpOneAlg.toRealSeq (d.G φ p a l) (↑n : ℤ) = _
  exact FiberTrivialization.equiv_symm_apply_equiv (E := ScaledRealZ ν) _ _


omit [NeZero L] in
/-- Negative stored modes pass through the returned map. -/
theorem G_toSeq_negSucc (a : XCheb ν L) (l : Fin L) (n : ℕ) :
    l1Chebyshev.toSeq (d.G φ p a l) (Int.negSucc n) =
      l1Chebyshev.toSeq (a l) (Int.negSucc n) := rfl

/-- The certified finite defect and exact tail inverse detect the nonnegative
raw Chebyshev recurrence. The negative storage is treated separately. -/
lemma chebyshevIvpCoeffs_zero_of_G_zero
    (hZ₀_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {a : XCheb ν L} (hG : d.G φ p a = 0) :
    ∀ l k, chebyshevIvpCoeffs φ p a l k = 0 := by
  refine d.approxInverse.seq_zero_of_defect_lt_one d.approxDeriv hZ₀_lt_one
    (d.toHeadData.tailCancel (tail N)) ?_
  intro l n
  rw [← d.G_toSeq_natCast φ p a l n, congrFun hG l]
  simp

omit [NeZero L] in
/-- Vanishing raw rows give a returned zero on storage with no negative modes. -/
theorem G_zero_of_chebyshevIvpCoeffs_zero {a : XCheb ν L}
    (hrows : ∀ l k, chebyshevIvpCoeffs φ p a l k = 0)
    (hneg : ∀ l n, l1Chebyshev.toSeq (a l) (Int.negSucc n) = 0) :
    d.G φ p a = 0 := by
  funext l
  apply l1Chebyshev.ext_natCast_negSucc
  · intro n
    rw [d.G_toSeq_natCast]
    simpa using d.approxInverse.action_zero hrows l n
  · intro n
    simpa [d.G_toSeq_negSucc φ p] using hneg l n

/-- Full returned zero requires both the recurrence and the inactive storage equations. -/
theorem G_eq_zero_iff_chebyshevIvpCoeffs_eq_zero
    (hhead : finiteBlockMatrixNorm ν d.defect.finBlock < 1) (a : XCheb ν L) :
    d.G φ p a = 0 ↔
      (∀ l k, chebyshevIvpCoeffs φ p a l k = 0) ∧
        ∀ l n, l1Chebyshev.toSeq (a l) (Int.negSucc n) = 0 := by
  constructor
  · intro hz
    refine ⟨d.chebyshevIvpCoeffs_zero_of_G_zero φ p hhead hz, ?_⟩
    intro l n
    rw [← d.G_toSeq_negSucc φ p, hz]
    simp
  · rintro ⟨hr, hn⟩
    exact d.G_zero_of_chebyshevIvpCoeffs_zero φ p hr hn

/-- Returned roots in a region correspond to roots of the raw recurrence in
one-sided storage. The recurrence is evaluated on the zero extension; no
condition on how the vector field reads arbitrary bilateral input is needed. -/
def oneSidedRootEquiv (hhead : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    (U : Set (XCheb ν L)) :
    {a // a ∈ U ∧ d.G φ p a = 0} ≃
      {b : Fin L → l1Weighted ν // oneSidedEmbed b ∈ U ∧
        ∀ l k, chebyshevIvpCoeffs φ p (oneSidedEmbed b) l k = 0} where
  toFun a := by
    have h := (d.G_eq_zero_iff_chebyshevIvpCoeffs_eq_zero φ p hhead a.val).1 a.property.2
    exact ⟨oneSidedRestrict a.val,
      by simpa only [(oneSidedEmbed_restrict_iff a.val).2 h.2] using And.intro a.property.1 h.1⟩
  invFun b := ⟨oneSidedEmbed b.val, b.property.1,
    d.G_zero_of_chebyshevIvpCoeffs_zero φ p b.property.2
      (fun l n => l1Chebyshev.natEmbed_toSeq_negSucc _ _)⟩
  left_inv a := Subtype.ext ((oneSidedEmbed_restrict_iff _).2
    ((d.G_eq_zero_iff_chebyshevIvpCoeffs_eq_zero φ p hhead _).1 a.property.2).2)
  right_inv b := Subtype.ext (oneSidedRestrict_embed b.val)

omit [NeZero L] in
/-- The Chebyshev certificate's centre uses only nonnegative stored modes.
The pullback of its ball is therefore a ball in the one-sided norm with the
same radius. -/
theorem oneSidedEmbed_mem_abar_ball_iff (a : Fin L → l1Weighted ν) {r : ℝ} :
    oneSidedEmbed a ∈ closedBall d.abar r ↔ a ∈ closedBall (oneSidedRestrict d.abar) r := by
  have hc := (oneSidedEmbed_restrict_iff d.abar).2 d.abar_toSeq_negSucc
  simp only [mem_closedBall, ← isometry_oneSidedEmbed.dist_eq a (oneSidedRestrict d.abar), hc]

/-- Restrict the certificate's selected returned root to nonnegative storage.
Its zero extension still belongs to the certificate ball and satisfies the raw rows. -/
def certifiedOneSidedRoot {r₀ : ℝ}
    (h : (∃! a ∈ closedBall d.abar r₀, d.G φ p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1) :
    {b : Fin L → l1Weighted ν // oneSidedEmbed b ∈ closedBall d.abar r₀ ∧
      ∀ l k, chebyshevIvpCoeffs φ p (oneSidedEmbed b) l k = 0} :=
  d.oneSidedRootEquiv φ p h.2 (closedBall d.abar r₀)
    ⟨h.1.exists.choose, h.1.exists.choose_spec⟩

/-- Zero extension recovers the exact witness selected by the returned certificate. -/
theorem certifiedOneSidedRoot_embed_eq {r₀ : ℝ}
    (h : (∃! a ∈ closedBall d.abar r₀, d.G φ p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1) :
    oneSidedEmbed (d.certifiedOneSidedRoot φ p h).val = h.1.exists.choose :=
  congrArg Subtype.val
    ((d.oneSidedRootEquiv φ p h.2 (closedBall d.abar r₀)).left_inv
      ⟨h.1.exists.choose, h.1.exists.choose_spec⟩)

/-- Transport the returned-root uniqueness to the raw recurrence in the one-sided ball. -/
theorem oneSided_existsUnique_of_certified {r₀ : ℝ}
    (h : (∃! a ∈ closedBall d.abar r₀, d.G φ p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1) :
    ∃! b : Fin L → l1Weighted ν, b ∈ closedBall (oneSidedRestrict d.abar) r₀ ∧
      ∀ l k, chebyshevIvpCoeffs φ p (oneSidedEmbed b) l k = 0 :=
  (existsUnique_congr fun b => and_congr (d.oneSidedEmbed_mem_abar_ball_iff b) Iff.rfl).mp
    ((d.oneSidedRootEquiv φ p h.2 (closedBall d.abar r₀)).existsUnique_subtype_congr.mp h.1)

omit [NeZero L] in
/-- The stored centre evaluates to its finite Chebyshev polynomial at every real argument.
The constant coefficient occurs once and the positive coefficients occur twice. -/
theorem eval_abar_eq_sum (i : Fin L) (t : ℝ) :
    l1Chebyshev.eval (d.abar i) t =
      ((d.abar_Q i).getD 0 0 : ℝ) + 2 * ∑ k ∈ Finset.range N,
        ((d.abar_Q i).getD (k + 1) 0 : ℝ) *
          (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t := by
  unfold l1Chebyshev.eval
  rw [show l1Chebyshev.toSeq (d.abar i) 0 = ((d.abar_Q i).getD 0 0 : ℝ)
        from d.abar_toSeq_eq i 0,
    tsum_eq_sum (s := Finset.range N)]
  · simp only [d.abar_toSeq_eq]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [d.abar_toSeq_eq, d.toHeadData.abar_Q_getD_eq_zero i _ (Nat.lt_succ_of_le hk),
      Rat.cast_zero, zero_mul]

/-- Bound the physical component error of the certificate's selected root
about the realization of its actual centre. -/
theorem abs_x_sol_sub_centre_le_of_certified {r₀ : ℝ}
    (h : (∃! a ∈ closedBall d.abar r₀, d.G φ p a = 0) ∧
      finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {t K : ℝ} (ht : |t| ≤ 1)
    (hK : ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ K) (i : Fin L) :
    |x_sol (oneSidedEmbed (d.certifiedOneSidedRoot φ p h).val) t i - x_sol d.abar t i| ≤ K * r₀ := by
  let b := d.certifiedOneSidedRoot φ p h
  let E : l1Chebyshev ν →L[ℝ] ℝ := l1Chebyshev.evalAtCLM t ht
  have hdiff : ‖oneSidedEmbed b.val i - d.abar i‖ ≤ r₀ :=
    (norm_le_pi_norm (oneSidedEmbed b.val - d.abar) i).trans
      (mem_closedBall_iff_norm.mp b.property.1)
  change ‖E (oneSidedEmbed b.val i) - E (d.abar i)‖ ≤ K * r₀
  rw [← map_sub]
  exact E.le_of_opNorm_le_of_le hK hdiff

/-! ### From a certified zero to a certified solution -/

variable (f : (Fin L → ℝ) → Fin L → ℝ) (xTilde : XCheb ν L)

omit [NeZero L] in
/-- The trajectory of a point of the certificate ball stays in `closedBall 0 R` as soon as
`R` dominates `C(‖ā‖ + r₀)`, for a proved uniform evaluator bound `C`. -/
lemma x_sol_mem_closedBall_of_evalBound (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ)) {r₀ R : ℝ}
    (hball : xTilde ∈ closedBall (abar d) r₀) (hR : (C : ℝ) * (‖abar d‖ + r₀) ≤ R)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    x_sol xTilde t ∈ closedBall (0 : Fin L → ℝ) R :=
  closedBall_subset_closedBall
    ((mul_le_mul_of_nonneg_left (norm_le_of_mem_closedBall hball) C.coe_nonneg).trans hR)
    (eval_traj_in_closedBall_of_evalBound C h_eval xTilde ht)

omit [NeZero L] in
/-- Realize a specified witness from its raw rows and enclosure. -/
theorem x_sol_isSolution_of_rows_of_evalBound (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ))
    (hφ : ∀ (l : Fin L) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      l1Chebyshev.eval (φ xTilde l) t = f (fun i => l1Chebyshev.eval (xTilde i) t) l)
    {r₀ R : ℝ} (hball : xTilde ∈ closedBall (abar d) r₀)
    (hrows : ∀ l k, chebyshevIvpCoeffs φ p xTilde l k = 0)
    (hR : (C : ℝ) * (‖abar d‖ + r₀) ≤ R) :
    IsSolution f p R (x_sol xTilde) := by
  obtain ⟨hinit, hcont, hderiv, -⟩ := solves_ODE_of_F_zero φ p xTilde f hφ hrows
  exact ⟨funext hinit, hcont,
    fun t ht => d.x_sol_mem_closedBall_of_evalBound xTilde C h_eval hball hR ht, hderiv⟩

/-- **Existence**: the T-series of a certified zero solves the IVP on `[-1, 1]`. -/
theorem x_sol_isSolution_of_evalBound (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ))
    (hφ : ∀ (a : XCheb ν L) (l : Fin L) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      l1Chebyshev.eval (φ a l) t = f (fun i => l1Chebyshev.eval (a i) t) l)
    (hZ₀_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1) {r₀ R : ℝ}
    (hball : xTilde ∈ closedBall (abar d) r₀) (hG : d.G φ p xTilde = 0)
    (hR : (C : ℝ) * (‖abar d‖ + r₀) ≤ R) :
    IsSolution f p R (x_sol xTilde) :=
  d.x_sol_isSolution_of_rows_of_evalBound φ p f xTilde C h_eval (hφ xTilde) hball
    (d.chebyshevIvpCoeffs_zero_of_G_zero φ p hZ₀_lt_one hG) hR

/-- **Pinning**: any solution staying in the trajectory ball agrees with the canonical one
on `[-1, 1]` (Picard–Lindelöf from the endpoint `t = -1`). -/
theorem solution_eq_canonical_of_evalBound (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ))
    (hφ : ∀ (a : XCheb ν L) (l : Fin L) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      l1Chebyshev.eval (φ a l) t = f (fun i => l1Chebyshev.eval (a i) t) l)
    (hZ₀_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1) {K : NNReal} {r₀ R : ℝ}
    (hf_lip : LipschitzOnWith K f (closedBall (0 : Fin L → ℝ) R))
    (hball : xTilde ∈ closedBall (abar d) r₀) (hG : d.G φ p xTilde = 0)
    (hR : (C : ℝ) * (‖abar d‖ + r₀) ≤ R)
    (g : ℝ → Fin L → ℝ) (hg : IsSolution f p R g) :
    EqOn g (x_sol xTilde) (Icc (-1 : ℝ) 1) :=
  hg.eqOn
    (d.x_sol_isSolution_of_evalBound φ p f xTilde C h_eval hφ hZ₀_lt_one hball hG hR) hf_lip

end ChebyshevData

namespace ChebyshevData

variable [NeZero L] [Fact (1 ≤ (ν : ℝ))] (d : ChebyshevData ν L N)
  (φ : XCheb ν L → Fin L → l1Chebyshev ν) (p : Fin L → ℝ)
  (f : (Fin L → ℝ) → Fin L → ℝ)

/-- **Existence + uniqueness on `[-1, 1]`**, from the four radii-polynomial bounds
together with a proved uniform evaluator bound. The coefficient witness exposes the
canonical trajectory `x_sol xTilde`, the object of `analyticOnNhd_x_sol`. Uniqueness is
modulo `Set.EqOn`: competitors may differ outside `[-1, 1]`.

`hφ` says that the coefficient nonlinearity `φ` evaluates to the ODE vector field `f`.
When both interpret the same `CompPoly` system, `MvPolyBridge.CompPoly.Chebyshev.eval_eval`
supplies this identity through the physical Chebyshev evaluation character. The theorem
also accepts any other nonlinearity with this identity. The radii-polynomial bounds,
Lipschitz bound, and trajectory-radius bound remain separate hypotheses, as do the
finite-defect condition `hZ₀_lt_one` and the differentiability `hG_diff` of `G`.
No analyticity is asserted — see the module docstring. -/
theorem solution_existsUnique_of_evalBound (C : NNReal)
    (h_eval : ∀ (t : ℝ) (ht : |t| ≤ 1),
      ‖(l1Chebyshev.evalAtCLM t ht : l1Chebyshev ν →L[ℝ] ℝ)‖ ≤ (C : ℝ))
    (hφ : ∀ (a : XCheb ν L) (l : Fin L) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      l1Chebyshev.eval (φ a l) t = f (fun i => l1Chebyshev.eval (a i) t) l)
    (hZ₀_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    (hG_diff : Differentiable ℝ (d.G φ p))
    {Y₀ Z₀ Z₁ Z₂_val r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖d.G φ p (abar d)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ (XCheb ν L) - d.composedApproxCLM‖ ≤ Z₀)
    (hZ₁ : ‖d.composedApproxCLM - fderiv ℝ (d.G φ p) (abar d)‖ ≤ Z₁)
    (hZ₂ : ∀ c ∈ closedBall (abar d) r₀,
      ‖fderiv ℝ (d.G φ p) c - fderiv ℝ (d.G φ p) (abar d)‖ ≤ Z₂_val * r₀)
    (h_radii : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂_val) r₀ < 0)
    {K : NNReal} {R : ℝ}
    (hf_lip : LipschitzOnWith K f (closedBall (0 : Fin L → ℝ) R))
    (hR : (C : ℝ) * (‖abar d‖ + r₀) ≤ R) :
    ∃ xTilde : XCheb ν L, IsSolution f p R (x_sol xTilde) ∧
      ∀ g' : ℝ → Fin L → ℝ, IsSolution f p R g' →
        EqOn g' (x_sol xTilde) (Icc (-1 : ℝ) 1) := by
  obtain ⟨xTilde, hball, hG⟩ :=
    (d.existsUnique φ p hG_diff hr₀ hY₀ hZ₀ hZ₁ hZ₂ h_radii).exists
  have hsol := d.x_sol_isSolution_of_evalBound φ p f xTilde C h_eval hφ hZ₀_lt_one hball hG hR
  exact ⟨xTilde, hsol, fun _ hg' => hg'.eqOn hsol hf_lip⟩

end ChebyshevData

end ChebyshevIVP

end
