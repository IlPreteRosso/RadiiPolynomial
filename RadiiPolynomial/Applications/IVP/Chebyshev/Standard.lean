import RadiiPolynomial.Applications.IVP.HeadData
import RadiiPolynomial.Applications.IVP.Chebyshev.BlockDiagonal
import RadiiPolynomial.Operators.BlockDiagonal.Composition
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Evaluation

/-!
# Chebyshev interpretation of finite IVP data

The stored finite input is shared with the Taylor family. Its Chebyshev
interpretation uses a one-sided centre in bilateral storage and the
reciprocal doubled degree tail. The vector field and boundary value are
supplied independently.
-/

open scoped BigOperators Topology NNReal ENNReal
open RadiiPolynomial ChebyshevIVP

noncomputable section

namespace ChebyshevIVP

variable {ν : PosReal} {L N : ℕ} [NeZero L] [Fact (1 ≤ (ν : ℝ))]

/-- Interpret a finite head at the Chebyshev weight. This interpretation
selects bilateral storage with a one-sided centre and the doubled-degree
raw tail. -/
structure ChebyshevData (ν : PosReal) (L N : ℕ) extends IVP.HeadData.AtWeight ν L N

/-- Select the Chebyshev numerical interpretation. -/
def ofHeadData (q : IVP.HeadData L N) (ν : PosReal)
    (hν : (ν : ℝ) = (q.ν_q : ℝ)) : ChebyshevData ν L N :=
  ⟨⟨q, hν⟩⟩

/-- The raw leading Chebyshev row has multiplier `2n`. -/
def tail (N : ℕ) : IVP.ReciprocalTail N where
  row := fun n => 2 * (n : ℝ)
  lower := 2 * ((N : ℝ) + 1)
  lower_pos := by positivity
  lower_le n hn := by
    have h : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith

namespace ChebyshevData

variable (d : ChebyshevData ν L N)

abbrev approxInverse : SystemBlockDiagData L N := d.toHeadData.approxInverse (tail N)

abbrev approxDeriv : BlockDiagOp L N := d.toHeadData.approxDeriv (tail N)

abbrev defect : SystemBlockDiagData L N := d.toHeadData.defect (tail N)

omit [NeZero L] [Fact (1 ≤ (ν : ℝ))] in
/-- On the tail the Chebyshev return divides the raw row by `2n`. -/
lemma htail_diag_inv (l : Fin L) (n : ℕ) (hn : N < n) :
    d.approxInverse.tailDiag l n = 1 / (2 * (↑n : ℝ)) :=
  (tail N).diagonal_eq hn

/-- Interpret the centre in nonnegative storage slots only. -/
def abar : XCheb ν L := fun l =>
  ⟨⟨ChebyshevIVP.embedNatToInt (fun n => ((d.abar_Q l).getD n 0 : ℝ)),
    embedNatToInt_memℓp_of_finSupp _ N fun n hn => by
      rw [d.toHeadData.abar_Q_getD_eq_zero l n hn, Rat.cast_zero]⟩⟩

omit [NeZero L] in
lemma abar_toSeq_eq (l : Fin L) (k : ℕ) :
    l1Chebyshev.toSeq (abar d l) (↑k : ℤ) = ((d.abar_Q l).getD k 0 : ℝ) := by
  simp [abar, l1Chebyshev.toSeq, lpOneAlg.toRealSeq]

omit [NeZero L] in
/-- The stored candidate vanishes at negative indices (`embedNatToInt` is one-sided). -/
lemma abar_toSeq_negSucc (l : Fin L) (n : ℕ) :
    l1Chebyshev.toSeq (abar d l) (-((n : ℤ) + 1)) = 0 := by
  show (FiberTrivialization.equiv (E := ScaledRealZ ν) (-((n : ℤ) + 1))).symm
    (ChebyshevIVP.embedNatToInt (fun k => ((d.abar_Q l).getD k 0 : ℝ)) (-((n : ℤ) + 1))) = _
  rw [(Int.negSucc_eq n).symm]
  rw [ChebyshevIVP.embedNatToInt_negSucc, FiberTrivialization.equiv_symm_zero]

omit [NeZero L] in
/-- `‖ā l‖ ≤ ‖S(ā l)‖`: the stored candidate lives on the indices `0..N`, so its norm is
dominated by the norm of its symmetrization — the bridge from a certificate's exact-ℚ
bound on `‖S(ā)‖` (the quantity the Chebyshev certificate evaluates) to the trajectory
radius `‖ā‖ + r₀` of the solution faces. -/
lemma norm_abar_le_norm_symmetrize (l : Fin L) :
    ‖abar d l‖ ≤ ‖l1Chebyshev.symmetrize (abar d l)‖ :=
  l1Chebyshev.norm_le_norm_symmetrize_of_neg_eq_zero _ (d.abar_toSeq_negSucc l)

/-! ## 5. Composed Map G (needs φ, p) -/

/-- The composed Chebyshev IVP map: `G = A ∘ F` on the modes `k ≥ 0`; the negative modes
are not acted on and pass through from the argument (`embedWithPassThrough`). -/
def G (φ : XCheb ν L → Fin L → l1Chebyshev ν) (p : Fin L → ℝ) :
    XCheb ν L → XCheb ν L :=
  chebyshevIvpMap d.approxInverse φ p
    (chebyshevIvpMap_mem_of_tailDiag_half _ φ p d.htail_diag_inv)

/-! ## 6. Composed Approximate Derivative CLM on XCheb -/

/-- The composed approximate derivative as a CLM on XCheb.
Acts as identity on negative and tail modes, finite block action on modes 0..N. -/
def composedApproxCLM : XCheb ν L →L[ℝ] XCheb ν L :=
  composedApproxCheb d.defect

/-! ## 7. Z₀ Bound -/

/-- Z₀ bound: `‖id - composedApproxCLM‖ ≤ Z₀`. -/
lemma Z₀_le {Z₀ : ℝ}
    (hZ₀ : finiteBlockMatrixNorm ν (defectOfBlockDiagOp d.approxInverse d.approxDeriv).finBlock
      ≤ Z₀) :
    ‖ContinuousLinearMap.id ℝ (XCheb ν L) - d.composedApproxCLM‖ ≤ Z₀ :=
  composedApproxCheb_Z₀ _ hZ₀

/-- Radii-polynomial negativity makes the finite defect strictly smaller than one.
Chebyshev mirror of `IVP.TaylorData.defect_finBlockNorm_lt_one_of_radii`: it is the
injectivity fact that returning from the preconditioned map `G` to the raw coefficient
residual needs, and it is derived from the same four bounds the certificate already
proves — in particular from the finite-block form of `Z₀`, so no separate
`‖defect‖ < 1` obligation is stated at the example level. -/
lemma defect_finBlockNorm_lt_one_of_radii
    (φ : XCheb ν L → Fin L → l1Chebyshev ν) (p : Fin L → ℝ)
    {Y₀ Z₀ Z₁ Z₂_val r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖d.G φ p (abar d)‖ ≤ Y₀)
    (hZ₀fin : finiteBlockMatrixNorm ν d.defect.finBlock ≤ Z₀)
    (hZ₁ : ‖d.composedApproxCLM - fderiv ℝ (d.G φ p) (abar d)‖ ≤ Z₁)
    (hZ₂ : ∀ c ∈ Metric.closedBall (abar d) r₀,
      ‖fderiv ℝ (d.G φ p) c - fderiv ℝ (d.G φ p) (abar d)‖ ≤ Z₂_val * r₀)
    (h_radii : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂_val) r₀ < 0) :
    finiteBlockMatrixNorm ν d.defect.finBlock < 1 := by
  have hY₀_nonneg : 0 ≤ Y₀ := (norm_nonneg _).trans hY₀
  have hZ₁_nonneg : 0 ≤ Z₁ := (norm_nonneg _).trans hZ₁
  have hZ₂r_nonneg : 0 ≤ Z₂_val * r₀ :=
    (norm_nonneg _).trans (hZ₂ (abar d) (Metric.mem_closedBall_self hr₀.le))
  exact IVP.HeadData.defect_bound_lt_one
    (Z₂ := fun _ => Z₂_val) hr₀ hY₀_nonneg hZ₀fin hZ₁_nonneg hZ₂r_nonneg h_radii

/-! ## 8. Main Existence/Uniqueness -/

/-- Main existence/uniqueness theorem for standard Chebyshev IVP systems.
The user provides equation-specific bounds and the differentiability `hG_diff` of `G`; the
membership of `G(a)` is discharged inside `G` (`chebyshevIvpMap_mem_of_tailDiag_half` at
`htail_diag_inv`). -/
theorem existsUnique
    (φ : XCheb ν L → Fin L → l1Chebyshev ν) (p : Fin L → ℝ)
    (hG_diff : Differentiable ℝ (d.G φ p))
    {Y₀ Z₀ Z₁ Z₂_val r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hY₀ : ‖d.G φ p (abar d)‖ ≤ Y₀)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ (XCheb ν L) - d.composedApproxCLM‖ ≤ Z₀)
    (hZ₁ : ‖d.composedApproxCLM - fderiv ℝ (d.G φ p) (abar d)‖ ≤ Z₁)
    (hZ₂ : ∀ c ∈ Metric.closedBall (abar d) r₀,
      ‖fderiv ℝ (d.G φ p) c - fderiv ℝ (d.G φ p) (abar d)‖ ≤ Z₂_val * r₀)
    (h_radii : generalRadiiPolynomial Y₀ Z₀ Z₁ (fun _ => Z₂_val) r₀ < 0) :
    ∃! xTilde ∈ Metric.closedBall (abar d) r₀, d.G φ p xTilde = 0 :=
  chebyshev_system_theorem (d.G φ p) (abar d) hG_diff d.composedApproxCLM
    hr₀ hY₀ hZ₀ hZ₁ hZ₂ h_radii

end ChebyshevData

end ChebyshevIVP

end
