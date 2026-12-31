import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Algebra
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Evaluation
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Physical realization of a recurrence algebra

The characters of the selected recurrence product assemble to a contractive
algebra map on the closed interval. Thus the same algebra operations used in a
coefficient computation give pointwise operations on its realized series.
-/

noncomputable section

namespace RadiiPolynomial.Recurrence.Model

open WeightedBasis

variable {c w : ℕ → ℝ} [PosWeight w] (M : Model c w)
  (h0 : c 0 = 0) (hh : ∀ n, c n ≤ 1/2) (hw : ∀ n, 1 ≤ w n)

include h0 hh hw in
private theorem exists_realize :
    ∃ R : M.Series →A[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ),
      (∀ x, ‖R x‖ ≤ ‖x‖) ∧ ∀ n t, R (M.basis n) t = mode c t n := by
  choose! F hf using fun (t : ℝ) (ht : |t| ≤ 1) => M.isProduct.observe t h0 hh hw ht
  have ht (t : Set.Icc (-1 : ℝ) 1) : |t.val| ≤ 1 := abs_le.mpr t.property
  let L : M.Series →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    { toFun := fun x => ⟨fun t => F t x.raw,
        (continuousOn_of_mode c F (fun t h => (hf t h).1)
          (fun t h => (hf t h).2.2.2.1) x.raw).domRestrict⟩
      map_add' := by
        intro x y
        ext t
        exact map_add (F t) x.raw y.raw
      map_smul' := by
        intro a x
        ext t
        exact map_smul (F t) a x.raw }
  have bound (x : M.Series) : ‖L x‖ ≤ ‖x‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    exact ((F t).le_of_opNorm_le (hf t (ht t)).1 x.raw).trans (by rw [one_mul]; exact le_rfl)
  have unit : L 1 = 1 := by
    ext t
    exact (hf t (ht t)).2.1
  have prod (x y : M.Series) : L (x * y) = L x * L y := by
    ext t
    exact (hf t (ht t)).2.2.2.2 x.raw y.raw
  exact ⟨⟨AlgHom.ofLinearMap L unit prod,
    (L.mkContinuous 1 (fun x => by rw [one_mul]; exact bound x)).continuous⟩,
    bound, fun n t => (hf t (ht t)).2.2.2.1 n⟩

/-- Realize the selected recurrence product as pointwise multiplication on the interval. -/
def realize : M.Series →A[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  (M.exists_realize h0 hh hw).choose

/-- The weighted coefficient norm bounds the uniform norm. -/
theorem norm_realize_le (x : M.Series) : ‖M.realize h0 hh hw x‖ ≤ ‖x‖ :=
  (M.exists_realize h0 hh hw).choose_spec.1 x

/-- The character at a physical point, including either endpoint. -/
def eval (t : Set.Icc (-1 : ℝ) 1) : M.Series →A[ℝ] ℝ :=
  { toAlgHom := (ContinuousMap.evalAlgHom ℝ ℝ t).comp (M.realize h0 hh hw).toAlgHom
    cont := (continuous_eval_const t).comp (M.realize h0 hh hw).continuous }

/-- Pointwise readback of a realization. -/
theorem realize_apply (t : Set.Icc (-1 : ℝ) 1) (x : M.Series) :
    M.realize h0 hh hw x t = M.eval h0 hh hw t x := rfl

/-- A basis vector reads as the corresponding normalized mode. -/
@[simp] theorem eval_basis (t : Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    M.eval h0 hh hw t (M.basis n) = mode c t n :=
  (M.exists_realize h0 hh hw).choose_spec.2 n t

/-- The first mode reads as the coordinate itself. -/
theorem eval_generator (t : Set.Icc (-1 : ℝ) 1) :
    M.eval h0 hh hw t (M.basis 1) = t.val :=
  M.eval_basis h0 hh hw t 1

/-- Evaluation is contractive. -/
theorem norm_eval_le (t : Set.Icc (-1 : ℝ) 1) (x : M.Series) :
    ‖M.eval h0 hh hw t x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_coe_le_norm (M.realize h0 hh hw x) t).trans (M.norm_realize_le h0 hh hw x)

/-- Evaluation sums the actual coefficients against the normalized modes. -/
theorem hasSum_eval (t : Set.Icc (-1 : ℝ) 1) (x : M.Series) :
    HasSum (fun n => lpOneAlg.toRealSeq x.raw n * mode c t n) (M.eval h0 hh hw t x) := by
  let F := (M.eval h0 hh hw t).toContinuousLinearMap.comp
    M.rawEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact hasSum_of_mode c t F (M.eval_basis h0 hh hw t) x.raw

end RadiiPolynomial.Recurrence.Model
