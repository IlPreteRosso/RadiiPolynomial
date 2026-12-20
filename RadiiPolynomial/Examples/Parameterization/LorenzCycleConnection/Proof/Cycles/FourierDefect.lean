import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RawDerivativeColumns

/-! The defect `I − fullReturn o ∘ rawJac o` of the return and its bound, by covered columns
(`lpOneAlg.BlockReturn.norm_defect_le`): a head column of `rawJac o` is the head vector of the
derivative head column plus the weak off-head column; a tail column is the tail symbol times its
atom plus the weak off-head column, cancelled by the tail coefficient. -/

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim

private theorem off_cost (o : Label) (p : Slot) :
    ‖offAtom o p‖ ≤ (nearThousand o:ℝ)/1000 * FiberTrivialization.weight (E:=WeightedScalar ℂ w) p := by
  rw [WeightedScalar.fiberTrivialization_weight]
  cases p with
  | mode n j k => exact off_column_bound _ _ _ _
  | frequency | rate => simp only [offAtom,norm_zero,w,mul_one]; positivity

/-- A head column of the derivative's head block is the head vector of that column. -/
private theorem head_column_embed (o : Label) (j : Fin dim) :
    weakHeadColumn o (slotOf j) =
      lpOneAlg.BlockReturn.embed (𝕜 := ℂ) weak cycleLayout (fun k => derivativeHead o k j) := by
  apply lpOneAlg.ext_toRealSeq; funext p
  cases hp : indexOf p with
  | none =>
    rw [weakHeadColumn, weakHeadSum_tail _ _ hp,
      lpOneAlg.BlockReturn.toRealSeq_embed_tail weak cycleLayout _ hp]
  | some i =>
    rw [← slot_index hp, weakHeadColumn, weakHeadSum_head, projectAtom, index_slot,
      matrixCLM_single, column_coeff]
    exact (lpOneAlg.BlockReturn.toRealSeq_embed_head weak cycleLayout
      (fun k => derivativeHead o k j) i).symm

/-- The head rows of a head column of the defect are the column of `I − M N`. -/
private theorem head_defect_column (o : Label) (jq : Fin dim) :
    ∑ i, ‖(if i = jq then 1 else 0) - ∑ k, returnHead o i k * derivativeHead o k jq‖ *
      w (slotOf i) ≤ 1/1000 * w (slotOf jq) := by
  let H := ContinuousLinearMap.id ℂ (Head seriesWeight) -
    (matrixCLM seriesWeight seriesWeight (returnHead o)).comp
      (matrixCLM seriesWeight seriesWeight (derivativeHead o))
  have hrow (i : Fin dim) : lpOneAlg.toRealSeq (H (lpOneAlg.single jq 1)) i =
      (if i = jq then 1 else 0) - ∑ k, returnHead o i k * derivativeHead o k jq := by
    simp only [H, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, lpOneAlg.toRealSeq_sub, Pi.sub_apply, matrixCLM_single,
      matrixCLM_coeff, column_coeff, lpOneAlg.toRealSeq_single]
  have hb : ‖H (lpOneAlg.single jq 1)‖ ≤ 1/1000 * seriesWeight jq := by
    refine (H.le_opNorm _).trans ?_
    rw [lpOneAlg.norm_single, WeightedScalar.fiberTrivialization_weight, norm_one, one_mul]
    exact mul_le_mul_of_nonneg_right (finite_derivative_defect o) (PosWeight.weight_nonneg _)
  have hs : ‖H (lpOneAlg.single jq 1)‖ =
      ∑ i, ‖lpOneAlg.toRealSeq (H (lpOneAlg.single jq 1)) i‖ * seriesWeight i := by
    rw [lpOneAlg.norm_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lpOneAlg.norm_eq_abs_toReal_mul_weight, WeightedScalar.fiberTrivialization_weight]
  simpa only [hrow, w_slot, seriesWeight] using hs.symm.trans_le hb

/-- The defect of the return against the raw derivative, `I − fullReturn o ∘ rawJac o`. -/
def defect (o : Label) : State →L[ℂ] State :=
  ContinuousLinearMap.id ℂ _ - (fullReturn o).comp (rawJac o)

/-- The defect bound: the head columns cost `1/1000` (the finite defect `I − M N`) plus the
returned off-head column, the tail columns the returned off-head column alone. -/
theorem defect_norm (o : Label) : ‖defect o‖ ≤ (1 + (nearThousand o:ℝ))/1000 := by
  have hoff (q : Slot) : ‖fullReturn o (weakOff o q)‖ ≤ (nearThousand o:ℝ)/1000 * w q := by
    rw [return_off]
    simpa only [WeightedScalar.fiberTrivialization_weight] using off_cost o q
  refine lpOneAlg.BlockReturn.norm_defect_le w weak cycleLayout (returnHead o) (tailCoefficient o)
    ⟨weakC o, cycle_htail o⟩ (rawJac o) _ (by positivity) (fun j k => derivativeHead o k j)
    (fun j => weakOff o (slotOf j)) (fun j => ?_) (fun j => ?_)
    (fun q => (tailCoefficient o q)⁻¹) (weakOff o) (fun q hq => ?_)
    (fun q hq => mul_inv_cancel₀ (tailCoefficient_ne o q hq)) (fun q _ => ?_)
  · change rawJac o (stateAtom (slotOf j)) =
      lpOneAlg.BlockReturn.embed weak cycleLayout (fun k => derivativeHead o k j) +
        weakOff o (slotOf j)
    rw [rawJac_column, weakJacColumn, diag_zero_on_head o _ (by simp [index_slot]), add_zero,
      head_column_embed]
  · refine (add_le_add (head_defect_column o j) (hoff (slotOf j))).trans_eq ?_
    change (1:ℝ)/1000 * w (slotOf j) + (nearThousand o:ℝ)/1000 * w (slotOf j) =
      (1 + (nearThousand o:ℝ))/1000 * w (slotOf j)
    ring
  · cases q with
    | frequency | rate => simp [cycleLayout, indexOf] at hq
    | mode n j k =>
      have hk := index_none_mode.mp hq
      have h0 : weakHeadColumn o (.mode n j k) = 0 := by
        simp only [weakHeadColumn, projectAtom, show indexOf (.mode n j k) = none from hq,
          map_zero, weakHeadSum, lpOneAlg.toRealSeq_zero, Pi.zero_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [lpOneAlg.single_smul, zero_smul]
      change rawJac o (stateAtom (.mode n j k)) = _
      rw [rawJac_column, weakJacColumn, h0, zero_add, weakDiag, ite_eq_left hk, tailCoefficient,
        inv_inv,
        lpOneAlg.single_smul (E := WeightedScalar ℂ weak) _ (tailSymbol (center o) n.val k)]
  · refine (hoff q).trans (mul_le_mul_of_nonneg_right ?_ (w_pos _).le)
    linarith

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
