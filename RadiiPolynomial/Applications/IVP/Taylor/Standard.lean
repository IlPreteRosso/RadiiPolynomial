import RadiiPolynomial.Applications.IVP.HeadData
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.FiniteArray
import RadiiPolynomial.Applications.IVP.Taylor.Theorem
import RadiiPolynomial.Applications.IVP.Taylor.Jacobian

/-!
# Taylor interpretation of finite IVP data

The stored finite input is shared with the Chebyshev family. Its Taylor
interpretation uses one-sided weighted coefficients and the reciprocal degree
tail. The vector field and initial value are supplied independently.
-/

open scoped BigOperators Topology
open RadiiPolynomial

noncomputable section

namespace IVP

variable {ν : PosReal} {L N : ℕ} [NeZero L]

/-- Interpret a finite head at the Taylor weight. The type selects Taylor
storage and the raw degree tail; it adds no further numerical input. -/
structure TaylorData (ν : PosReal) (L N : ℕ) extends HeadData.AtWeight ν L N

def HeadData.taylor (q : HeadData L N) (ν : PosReal)
    (hν : (ν : ℝ) = (q.ν_q : ℝ)) : TaylorData ν L N :=
  ⟨⟨q, hν⟩⟩

/-- The raw leading Taylor row has multiplier `n`. -/
def taylorTail (N : ℕ) : ReciprocalTail N where
  row := fun n => (n : ℝ)
  lower := (N : ℝ) + 1
  lower_pos := by positivity
  lower_le n hn := by exact_mod_cast hn

namespace TaylorData

variable (d : TaylorData ν L N)

/-- The chosen finite return extends by the reciprocal degree diagonal. -/
abbrev approxInverse : SystemBlockDiagData L N :=
  d.toHeadData.approxInverse (taylorTail N)

abbrev approxDeriv : BlockDiagOp L N := d.toHeadData.approxDeriv (taylorTail N)

abbrev defect : SystemBlockDiagData L N := d.toHeadData.defect (taylorTail N)

/-- Tail bound as an executable rational. -/
abbrev approxInverse_tailBound_q : ℚ := 1 / (↑N + 1)

omit [NeZero L] in
lemma approxInverse_tailBound_eq :
    d.approxInverse.tailBound = ((approxInverse_tailBound_q (N := N) : ℚ) : ℝ) := by
  simp [HeadData.approxInverse, taylorTail, approxInverse_tailBound_q]

omit [NeZero L] in
lemma tailCancel (l : Fin L) (n : ℕ) (hn : N < n) :
    d.approxInverse.tailDiag l n * d.approxDeriv.tailDiag l n = 1 :=
  d.toHeadData.tailCancel (taylorTail N) l n hn

omit [NeZero L] in
lemma htail_diag_inv (l : Fin L) (n : ℕ) (hn : N < n) :
    d.approxInverse.tailDiag l n = 1 / (↑n : ℝ) :=
  (taylorTail N).diagonal_eq hn

/-- The comparison derivative after the return, with identity tail. -/
def composedApprox : SystemBlockDiagData L N :=
  d.approxInverse.composedApprox d.approxDeriv d.tailCancel

/-- Interpret the centre array in the weighted Taylor state. -/
def abar : XL1 ν L := fun l => l1Weighted.ofRatArray (d.abar_Q l)

omit [NeZero L] in
lemma abar_toSeq_eq (l : Fin L) (k : ℕ) :
    l1Weighted.toSeq (d.abar l) k = ((d.abar_Q l).getD k 0 : ℝ) :=
  l1Weighted.toSeq_ofRatArray _ _

/-! ## 5. Composed Map G (needs φ, x₀) -/

/-- The composed IVP map G = A ∘ F. -/
def G (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ) :
    XL1 ν L → XL1 ν L :=
  ivpMap d.approxInverse φ x₀ (ivpMap_mem_of_tailDiag_inv _ _ _ d.htail_diag_inv)

omit [NeZero L] in
lemma G_coeff (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (a : XL1 ν L) (l : Fin L) (n : ℕ) :
    l1Weighted.toSeq (d.G φ x₀ a l) n =
      d.approxInverse.action (ivpCoeffs φ x₀ a) l n :=
  ivpMap_coeff _ _ _ _ a l n

omit [NeZero L] in
/-- G is differentiable (generic). -/
lemma differentiable_G (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l)) :
    Differentiable ℝ (d.G φ x₀) :=
  differentiable_ivpMap d.approxInverse φ x₀ d.htail_diag_inv _ hφ_diff

/-! ## 6. Fderiv Infrastructure (needs φ data) -/

/-- composedApprox tail: identity on modes > N. -/
lemma composedApprox_toCLM_tail (h : XL1 ν L) (l : Fin L) (n : ℕ) (hn : N < n) :
    toCoeff (ν := ν) ((TaylorData.composedApprox d).toCLM (ν := ν) h) l n =
      toCoeff (ν := ν) h l n :=
  d.approxInverse.composedApprox_toCLM_tail d.approxDeriv d.tailCancel h l n hn

omit [NeZero L] in
/-- Fderiv of G on tail modes. -/
lemma fderiv_G_tail (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    (Dφ : (Fin L → l1Weighted ν) → Fin L → l1Weighted ν)
    (hDφ : ∀ h l, Dφ h l = (fderiv ℝ (fun a => φ a l) d.abar) h)
    (h : XL1 ν L) (l : Fin L) (n : ℕ) (hn : N < n) :
    toCoeff (ν := ν) ((fderiv ℝ (d.G φ x₀) d.abar h)) l n =
      toCoeff (ν := ν) h l n -
        toCoeff (ν := ν) (fun l => shiftDivN_CLM (Dφ h l)) l n := by
  show l1Weighted.toSeq _ n = _
  change l1Weighted.toSeq ((fderiv ℝ (ivpMap d.approxInverse φ x₀ _) d.abar h) l) n = _
  rw [fderiv_ivpMap_tail d.approxInverse φ x₀ d.htail_diag_inv _ hφ_diff d.abar h l n hn]
  rw [fderiv_ivpTail φ hφ_diff d.abar h l]
  simp only [toCoeff, l1Weighted.sub_toSeq, shiftDivN_CLM_apply]
  congr 1; congr 1
  exact congrArg shiftDivN (hDφ h l).symm

/-! ## 6'. Z₁ Bound (needs the finite Jacobian check and a derivative bound) -/

/-- The finite/tail decomposition of `composedApprox − DG(ā)` that both `Z₁` recipes
consume: finite modes vanish (the finite Jacobian check `hfin`, coefficient form) and
tail modes are `shiftDivN (Dφ h l)` (`composedApprox_toCLM_tail` + `fderiv_G_tail`). -/
private lemma composedApprox_sub_fderiv_G_toSeq
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    (hfin : ∀ (h : XL1 ν L) (l : Fin L) (n : ℕ), n ≤ N →
      toCoeff (ν := ν) ((TaylorData.composedApprox d).toCLM (ν := ν) h) l n =
        toCoeff (ν := ν) ((fderiv ℝ (d.G φ x₀) d.abar) h) l n)
    (Dφ : (Fin L → l1Weighted ν) → Fin L → l1Weighted ν)
    (hDφ : ∀ h l, Dφ h l = (fderiv ℝ (fun a => φ a l) d.abar) h) :
    (∀ (h : XL1 ν L) (l : Fin L) (n : ℕ), n ≤ N →
      l1Weighted.toSeq ((((TaylorData.composedApprox d).toCLM (ν := ν) -
        fderiv ℝ (d.G φ x₀) d.abar) h) l) n = 0) ∧
    (∀ (h : XL1 ν L) (l : Fin L) (n : ℕ), N < n →
      l1Weighted.toSeq ((((TaylorData.composedApprox d).toCLM (ν := ν) -
        fderiv ℝ (d.G φ x₀) d.abar) h) l) n =
        l1Weighted.toSeq (shiftDivN_CLM (Dφ h l)) n) := by
  refine ⟨fun h l n hn => ?_, fun h l n hn => ?_⟩
  · simp only [sub_apply, Pi.sub_apply, l1Weighted.sub_toSeq,
      sub_eq_zero]
    exact hfin h l n hn
  · have hc := d.composedApprox_toCLM_tail h l n hn
    have hf := d.fderiv_G_tail φ x₀ hφ_diff Dφ hDφ h l n hn
    simp only [sub_apply, Pi.sub_apply, l1Weighted.sub_toSeq]
    show toCoeff (ν := ν) ((TaylorData.composedApprox d).toCLM (ν := ν) h) l n -
        toCoeff (ν := ν) ((fderiv ℝ (d.G φ x₀) d.abar) h) l n = _
    rw [hc, hf]; simp [toCoeff]

/-- **`Z₁` recipe bound** `ν/(N+1) · K ≤ Z₁` for a `TaylorData` bundle: `IVP.ivp_Z₁_le`
with the finite/tail plumbing discharged. The certificate supplies the finite Jacobian
check `hfin` (coefficient form), its derivative map `Dφ` with the identification `hDφ`,
and the per-component bound `‖Dφ h l‖ ≤ K ‖h‖`. -/
theorem Z₁_le
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    (hfin : ∀ (h : XL1 ν L) (l : Fin L) (n : ℕ), n ≤ N →
      toCoeff (ν := ν) ((TaylorData.composedApprox d).toCLM (ν := ν) h) l n =
        toCoeff (ν := ν) ((fderiv ℝ (d.G φ x₀) d.abar) h) l n)
    (Dφ : (Fin L → l1Weighted ν) → Fin L → l1Weighted ν)
    (hDφ : ∀ h l, Dφ h l = (fderiv ℝ (fun a => φ a l) d.abar) h)
    {K : ℝ} (hK : 0 ≤ K)
    (hDφ_norm : ∀ (h : XL1 ν L) (l : Fin L), ‖Dφ h l‖ ≤ K * ‖h‖)
    {Z₁ : ℝ} (hZ₁ : (ν : ℝ) / ((N : ℝ) + 1) * K ≤ Z₁) :
    Z₁_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₁ := by
  obtain ⟨h1, h2⟩ := d.composedApprox_sub_fderiv_G_toSeq φ x₀ hφ_diff hfin Dφ hDφ
  show ‖(ContinuousLinearMap.id ℝ _).comp
    ((TaylorData.composedApprox d).toCLM (ν := ν) - fderiv ℝ (d.G φ x₀) d.abar)‖ ≤ _
  rw [ContinuousLinearMap.id_comp]
  exact ivp_Z₁_le (TaylorData.composedApprox d) (d.G φ x₀) d.abar Dφ h1 h2 hK hDφ_norm hZ₁

/-- **`Z₁` exact-column bound** for a `TaylorData` bundle: `IVP.ivp_Z₁_le_exact` with the
finite/tail plumbing discharged. Same inputs as `Z₁_le`, with the recipe `‖Dφ h l‖ ≤ K ‖h‖`
replaced by the per-component tail-tsum bound `hDtail` (an exact weighted column-sup). -/
theorem Z₁_le_exact
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    (hfin : ∀ (h : XL1 ν L) (l : Fin L) (n : ℕ), n ≤ N →
      toCoeff (ν := ν) ((TaylorData.composedApprox d).toCLM (ν := ν) h) l n =
        toCoeff (ν := ν) ((fderiv ℝ (d.G φ x₀) d.abar) h) l n)
    (Dφ : (Fin L → l1Weighted ν) → Fin L → l1Weighted ν)
    (hDφ : ∀ h l, Dφ h l = (fderiv ℝ (fun a => φ a l) d.abar) h)
    {C : ℝ} (hC : 0 ≤ C)
    (hDtail : ∀ (h : XL1 ν L) (l : Fin L),
      ∑' n, |l1Weighted.toSeq (shiftDivN (Dφ h l)) (n + (N + 1))| *
        (ν : ℝ) ^ (n + (N + 1)) ≤ C * ‖h‖)
    {Z₁ : ℝ} (hZ₁ : C ≤ Z₁) :
    Z₁_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₁ := by
  obtain ⟨h1, h2⟩ := d.composedApprox_sub_fderiv_G_toSeq φ x₀ hφ_diff hfin Dφ hDφ
  show ‖(ContinuousLinearMap.id ℝ _).comp
    ((TaylorData.composedApprox d).toCLM (ν := ν) - fderiv ℝ (d.G φ x₀) d.abar)‖ ≤ _
  rw [ContinuousLinearMap.id_comp]
  exact ivp_Z₁_le_exact (TaylorData.composedApprox d) (d.G φ x₀) d.abar Dφ h1 h2 hC hDtail hZ₁

end TaylorData

/-- composedApprox = fderiv(G) on finite modes (for TaylorData). -/
lemma TaylorData.composedApprox_eq_fderiv_G_fin
    {ν : PosReal} {L N : ℕ} [NeZero L]
    (d : TaylorData ν L N)
    (φ : XL1 ν L → Fin L → l1Weighted ν)
    (φ_spec : Fin L → MvPolynomial (Fin L) ℚ)
    (x₀ : Fin L → ℝ)
    (hφ_eq : ∀ a l, φ a l = MvPolynomial.aeval a (φ_spec l))
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    (Dφ_Q : Fin L → Fin L → ℕ → ℚ)
    (hDφ_Q : ∀ j m k, l1Weighted.toSeq (MvPolynomial.aeval d.abar (MvPolynomial.pderiv (↑m) (φ_spec j))) k = ((Dφ_Q j m k : ℚ) : ℝ))
    (hDF_nat : ∀ (j m : Fin L) (row col : Fin (N + 1)),
      (d.DF_col j m (col : ℕ)).getD (row : ℕ) 0 = ivp_DF_of_Dφ_nat Dφ_Q j m (row : ℕ) (col : ℕ))
    (h : XL1 ν L) (l : Fin L) (n : ℕ) (hn : n ≤ N) :
    toCoeff (ν := ν) ((TaylorData.composedApprox d).toCLM (ν := ν) h) l n =
      toCoeff (ν := ν) ((fderiv ℝ (d.G φ x₀) d.abar) h) l n :=
  composedApprox_eq_fderiv_fin d.approxInverse d.approxDeriv φ x₀ d.tailCancel
    d.htail_diag_inv _ hφ_diff d.abar
    (ivp_hDF_block_nat d.approxDeriv φ φ_spec x₀ d.abar
      hφ_eq hφ_diff Dφ_Q hDφ_Q
      d.DF_col (fun _ _ _ _ => rfl) hDF_nat)
    h l n hn

namespace TaylorData

variable {ν : PosReal} {L N : ℕ} [NeZero L] (d : TaylorData ν L N)

/-! ## 7. Z₀ Bound -/

/-- Z₀ bound via generic `IVP.ivp_Z₀_le`. -/
lemma Z₀_le {Z₀ : ℝ} (hZ₀ : finiteBlockMatrixNorm ν d.defect.finBlock ≤ Z₀) :
    Z₀_norm (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₀ :=
  IVP.ivp_Z₀_le d.approxInverse d.approxDeriv d.tailCancel hZ₀

/-! ## 7'. F-Zero Bridge (for the f-F bridge / `analytic_solution_unique`) -/

/-- The certified finite defect and exact tail inverse detect zeros of the raw
Taylor recurrence through its preconditioned return. -/
lemma ivpCoeffs_zero_of_G_zero
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hZ₀_lt_one : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {a : XL1 ν L} (hG : d.G φ x₀ a = 0) :
    ∀ l n, ivpCoeffs φ x₀ a l n = 0 :=
  d.approxInverse.seq_zero_of_defect_lt_one d.approxDeriv hZ₀_lt_one d.tailCancel
    fun l n => by
      rw [← d.G_coeff φ x₀ a l n, congrFun hG l]
      rfl

omit [NeZero L] in
/-- A vanishing IVP coefficient residual is sent to zero by the composed map `G`. -/
lemma G_zero_of_ivpCoeffs_zero
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    {a : XL1 ν L} (hF : ∀ l n, ivpCoeffs φ x₀ a l n = 0) :
    d.G φ x₀ a = 0 := by
  funext l
  apply l1Weighted.ext
  intro n
  change l1Weighted.toSeq (d.G φ x₀ a l) n = 0
  exact (d.G_coeff φ x₀ a l n).trans (d.approxInverse.action_zero hF l n)

/-- The preconditioned map `G` vanishes exactly when the underlying IVP coefficient
residual vanishes, provided the finite defect certifies injectivity of the approximate
inverse. -/
lemma G_eq_zero_iff_ivpCoeffs_eq_zero
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hdefect : finiteBlockMatrixNorm ν d.defect.finBlock < 1)
    {a : XL1 ν L} :
    d.G φ x₀ a = 0 ↔ ∀ l n, ivpCoeffs φ x₀ a l n = 0 :=
  ⟨d.ivpCoeffs_zero_of_G_zero φ x₀ hdefect,
    d.G_zero_of_ivpCoeffs_zero φ x₀⟩

/-- Radii-polynomial negativity makes the finite defect strictly smaller than one.
This is the injectivity fact needed to transport `G = 0` back to the source IVP
coefficient residual. -/
lemma defect_finBlockNorm_lt_one_of_radii
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    {Y₀ Z₀ Z₁ : ℝ} {Z₂ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : Y₀_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L)) ≤ Y₀)
    (hZ₀fin : finiteBlockMatrixNorm ν d.defect.finBlock ≤ Z₀)
    (hZ₁ : Z₁_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₁)
    (hZ₂ : ∀ c ∈ Metric.closedBall (d.abar : XL1 ν L) r₀,
      Z₂_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L)) c ≤
        Z₂ r₀ * r₀)
    (h_radii : generalRadiiPolynomial Y₀ Z₀ Z₁ Z₂ r₀ < 0) :
    finiteBlockMatrixNorm ν d.defect.finBlock < 1 := by
  have hY₀_nonneg : 0 ≤ Y₀ := (norm_nonneg _).trans hY₀
  have hZ₁_nonneg : 0 ≤ Z₁ := (norm_nonneg _).trans hZ₁
  have hZ₂r_nonneg : 0 ≤ Z₂ r₀ * r₀ :=
    (norm_nonneg _).trans (hZ₂ d.abar (Metric.mem_closedBall_self hr₀.le))
  exact HeadData.defect_bound_lt_one hr₀ hY₀_nonneg hZ₀fin hZ₁_nonneg hZ₂r_nonneg h_radii

/-! ## 8. Main Existence/Uniqueness Skeleton -/

/-- Main existence/uniqueness theorem for standard IVP systems.
The user provides equation-specific bounds; all structural hypotheses are auto-derived. -/
theorem existsUnique
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    {Y₀ Z₀ Z₁ : ℝ} {Z₂ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : Y₀_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L)) ≤ Y₀)
    (hZ₀ : Z₀_norm (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₀)
    (hZ₁ : Z₁_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₁)
    (hZ₂ : ∀ c ∈ Metric.closedBall (d.abar : XL1 ν L) r₀,
      Z₂_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L)) c ≤ Z₂ r₀ * r₀)
    (h_radii : generalRadiiPolynomial Y₀ Z₀ Z₁ Z₂ r₀ < 0) :
    ∃! xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀,
      d.G φ x₀ xTilde = 0 :=
  general_radii_polynomial_theorem hr₀ hY₀ hZ₀ hZ₁ hZ₂
    (d.differentiable_G φ x₀ hφ_diff) h_radii Function.injective_id

omit [NeZero L] in
/-- Read uniqueness of a returned zero through its two directional row laws
on the same region. The maps between solution subtypes preserve the state. -/
theorem existsUnique_rows_of_returned {φ : XL1 ν L → Fin L → l1Weighted ν} {x₀ : Fin L → ℝ}
    {s : Set (XL1 ν L)}
    (hzero : ∃! a ∈ s, d.G φ x₀ a = 0)
    (hrows : ∀ a ∈ s, d.G φ x₀ a = 0 ↔ ∀ l n, ivpCoeffs φ x₀ a l n = 0) :
    ∃! a ∈ s, ∀ l n, ivpCoeffs φ x₀ a l n = 0 :=
  (Equiv.subtypeEquivRight fun a => and_congr_right (hrows a)).existsUnique_subtype_congr.mp hzero

/-- Preferred existence/uniqueness theorem for standard IVP systems, stated at the
source coefficient residual rather than only at the preconditioned map `G`.

The finite `Z₀` certificate is used both for the canonical radii-polynomial bound (through
`Z₀_le`) and for the injectivity bridge `G = 0 ↔ ivpCoeffs = 0`
(`G_eq_zero_iff_ivpCoeffs_eq_zero`), which transports `existsUnique` along
`existsUnique_rows_of_returned`. -/
theorem existsUnique_ivpCoeffs
    (φ : XL1 ν L → Fin L → l1Weighted ν) (x₀ : Fin L → ℝ)
    (hφ_diff : ∀ l, Differentiable ℝ (fun a : XL1 ν L => φ a l))
    {Y₀ Z₀ Z₁ : ℝ} {Z₂ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : Y₀_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L)) ≤ Y₀)
    (hZ₀fin : finiteBlockMatrixNorm ν d.defect.finBlock ≤ Z₀)
    (hZ₁ : Z₁_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L))
      ((TaylorData.composedApprox d).toCLM (ν := ν)) ≤ Z₁)
    (hZ₂ : ∀ c ∈ Metric.closedBall (d.abar : XL1 ν L) r₀,
      Z₂_norm (d.G φ x₀) d.abar (ContinuousLinearMap.id ℝ (XL1 ν L)) c ≤
        Z₂ r₀ * r₀)
    (h_radii : generalRadiiPolynomial Y₀ Z₀ Z₁ Z₂ r₀ < 0) :
    ∃! xTilde ∈ Metric.closedBall (d.abar : XL1 ν L) r₀,
      ∀ l n, ivpCoeffs φ x₀ xTilde l n = 0 :=
  d.existsUnique_rows_of_returned
    (d.existsUnique φ x₀ hφ_diff hr₀ hY₀ (d.Z₀_le hZ₀fin) hZ₁ hZ₂ h_radii)
    (fun _ _ => d.G_eq_zero_iff_ivpCoeffs_eq_zero φ x₀
      (d.defect_finBlockNorm_lt_one_of_radii φ x₀ hr₀ hY₀ hZ₀fin hZ₁ hZ₂ h_radii))

end TaylorData

end IVP
