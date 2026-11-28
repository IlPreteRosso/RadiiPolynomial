import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Carrier
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Linear lifts from weighted ℓ¹

A continuous linear map out of `lpOneAlg M E` is determined by its values on the unit
singles (`continuousLinearMap_ext`). A weight-dominated family `v : M → F` induces
`liftCLM v C hv`, with its atom computation (`liftCLM_single`), application bound and
operator-norm bound. `eq_liftCLM_of_cols` and `exists_eq_liftCLM` recover a map from its
column family.
-/

open scoped BigOperators

noncomputable section

namespace RadiiPolynomial
namespace lpOneAlg

section Ext

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- **Determination on the atoms.** Two continuous linear maps out of a
weighted ℓ¹ space agreeing on the unit singles are equal — the uniqueness
half of the universal property. -/
theorem continuousLinearMap_ext ⦃ψ₁ ψ₂ : lpOneAlg M E →L[𝕜] B⦄
    (h : ∀ m, ψ₁ (single m 1) = ψ₂ (single m 1)) : ψ₁ = ψ₂ :=
  ContinuousLinearMap.ext_on dense_span_single (by rintro _ ⟨m, rfl⟩; exact h m)


end Ext

section Lift

variable {𝕜 : Type*} [NormedField 𝕜]
variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

omit [DecidableEq M] [CompleteSpace F] in
private theorem norm_smul_col_le (v : M → F) {C : ℝ}
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (h : lpOneAlg M E) (m : M) :
    ‖toRealSeq h m • v m‖ ≤ C * ‖h m‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (hv m) (norm_nonneg _)).trans (le_of_eq ?_)
  rw [norm_eq_abs_toReal_mul_weight h m]
  ring

omit [DecidableEq M] in
/-- The lift-induced series converges absolutely. -/
theorem liftCLM_summable (v : M → F) {C : ℝ}
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (h : lpOneAlg M E) :
    Summable (fun m => toRealSeq h m • v m) :=
  Summable.of_norm (((summable_norm h).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_smul_col_le v hv h))

omit [DecidableEq M] [CompleteSpace F] in
private theorem norm_tsum_liftFun_le (v : M → F) {C : ℝ}
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (h : lpOneAlg M E) :
    ‖∑' m, toRealSeq h m • v m‖ ≤ C * ‖h‖ := by
  have hmaj : Summable (fun m => ‖toRealSeq h m • v m‖) :=
    ((summable_norm h).mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _) (norm_smul_col_le v hv h)
  refine (norm_tsum_le_tsum_norm hmaj).trans ?_
  refine (hmaj.tsum_le_tsum (norm_smul_col_le v hv h)
    ((summable_norm h).mul_left C)).trans (le_of_eq ?_)
  rw [norm_eq_tsum]
  exact tsum_mul_left

/-- **The lift.** A column family `v : M → F` dominated by the weights,
`‖v m‖ ≤ C · ω_m`, induces the continuous linear map
`h ↦ ∑' m, toRealSeq h m • v m` out of the weighted ℓ¹ space, of norm at
most `C` (`norm_liftCLM_le`), sending each single to its column
(`liftCLM_single`). This builds maps OUT of the sequence space from column
data — not to be confused with `Operators/BlockDiagonal/Lift`, which lifts
ℕ-indexed data INTO a system space. -/
def liftCLM (v : M → F) (C : ℝ)
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m) :
    lpOneAlg M E →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun h => ∑' m, toRealSeq h m • v m
      map_add' := fun f g => by
        have hf := liftCLM_summable v hv f
        have hg := liftCLM_summable v hv g
        have hfun : (fun m => toRealSeq (f + g) m • v m)
            = fun m => toRealSeq f m • v m + toRealSeq g m • v m := by
          funext m
          rw [congr_fun (toRealSeq_add f g) m, Pi.add_apply, add_smul]
        rw [hfun]
        exact hf.tsum_add hg
      map_smul' := fun r f => by
        have hfun : (fun m => toRealSeq (r • f) m • v m)
            = fun m => r • (toRealSeq f m • v m) := by
          funext m
          rw [congr_fun (toRealSeq_smul r f) m, Pi.smul_apply, smul_eq_mul,
            mul_smul]
        rw [RingHom.id_apply, hfun]
        exact ((liftCLM_summable v hv f).tsum_const_smul r).symm ▸ rfl }
    C (fun h => norm_tsum_liftFun_le v hv h)

omit [DecidableEq M] in
theorem liftCLM_apply (v : M → F) (C : ℝ)
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (h : lpOneAlg M E) :
    liftCLM v C hv h = ∑' m, toRealSeq h m • v m := rfl

@[simp] theorem liftCLM_single (v : M → F) (C : ℝ)
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (m : M) (x : 𝕜) :
    liftCLM v C hv (single m x) = x • v m := by
  show (∑' k, toRealSeq (single (E := E) m x) k • v k) = x • v m
  rw [tsum_eq_single m]
  · rw [toRealSeq_single, ite_eq_left rfl]
  · intro k hk
    rw [toRealSeq_single, ite_eq_right hk, zero_smul]

omit [DecidableEq M] in
/-- Pointwise norm bound for the lift, valid for every `C` (no sign
hypothesis). -/
theorem norm_liftCLM_apply_le (v : M → F) (C : ℝ)
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (h : lpOneAlg M E) :
    ‖liftCLM v C hv h‖ ≤ C * ‖h‖ :=
  norm_tsum_liftFun_le v hv h

/-- **Every continuous linear map out of the space is a lift** (completeness
of the API): a map whose columns satisfy the weighted bound is the lift of
its column family. Converse pairing of `norm_le_of_cols`. -/
theorem eq_liftCLM_of_cols (W : lpOneAlg M E →L[𝕜] F) {C : ℝ}
    (hv : ∀ m, ‖W (single m 1)‖
      ≤ C * FiberTrivialization.weight (E := E) m) :
    liftCLM (fun m => W (single m 1)) C hv = W :=
  continuousLinearMap_ext fun m => by rw [liftCLM_single, one_smul]

end Lift

section LiftOpNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)]
variable [∀ m, NormedSpace 𝕜 (E m)] [FiberTrivialization 𝕜 M E] [DecidableEq M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

omit [DecidableEq M] in
theorem norm_liftCLM_le (v : M → F) {C : ℝ}
    (hv : ∀ m, ‖v m‖ ≤ C * FiberTrivialization.weight (E := E) m)
    (hC : 0 ≤ C) :
    ‖liftCLM v C hv‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_liftCLM_apply_le v C hv)

/-- Every continuous linear map out of the space is the lift of its column
family at the operator norm. -/
theorem exists_eq_liftCLM (W : lpOneAlg M E →L[𝕜] F) :
    ∃ hv : ∀ m, ‖W (single m 1)‖
      ≤ ‖W‖ * FiberTrivialization.weight (E := E) m,
      liftCLM (fun m => W (single m 1)) ‖W‖ hv = W := by
  have hv : ∀ m, ‖W (single m 1)‖
      ≤ ‖W‖ * FiberTrivialization.weight (E := E) m := fun m => by
    have h := W.le_opNorm (single m 1)
    rwa [norm_single, norm_one, one_mul] at h
  exact ⟨hv, eq_liftCLM_of_cols W hv⟩

end LiftOpNorm

end lpOneAlg

end RadiiPolynomial

end
