import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CosineHead
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Plancherel
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.MatrixData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Residual

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped RealInnerProductSpace Matrix FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

variable {N : ℕ}

def tailMass (W : Fin (N+1) → ℝ) : ℝ :=
  ∑ i, if i = (0 : Fin (N+1)) then 0 else 2*|W i|

private theorem cosineTable_sub_const (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) :
    cosineTable d W x - W 0 =
      ∑ i, if i = (0 : Fin (N+1)) then 0 else 2 * W i * Real.cos (i.val * Real.pi / d * x) := by
  have he (i : Fin (N+1)) :
      (if i.val = 0 then 1 else 2) * W i * Real.cos (i.val * Real.pi / d * x) =
        (if i = 0 then W 0 else 0) +
          (if i = (0 : Fin (N+1)) then 0 else 2 * W i * Real.cos (i.val * Real.pi / d * x)) := by
    by_cases hi : i = 0
    · subst i
      simp
    · have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, h0]
  unfold cosineTable
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  ring

theorem cosineTable_abs_sub_const_le (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) :
    |cosineTable d W x - W 0| ≤ tailMass W := by
  rw [cosineTable_sub_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  · simp only [ite_eq_right hi, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)

def tailWeight (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (-d) d then cosineTable d W x else 1

theorem tailWeight_even (d : ℝ) (W : Fin (N+1) → ℝ) :
    Function.Even (tailWeight d W) := by
  intro x
  have h : -x ∈ Ioo (-d) d ↔ x ∈ Ioo (-d) d := by
    simp only [mem_Ioo]
    constructor <;> (intro h; exact ⟨by linarith [h.2], by linarith [h.1]⟩)
  simp only [tailWeight, h]
  congr 1
  simp only [cosineTable, mul_neg, Real.cos_neg]

theorem tailWeight_measurable (d : ℝ) (W : Fin (N+1) → ℝ) :
    Measurable (tailWeight d W) := by
  apply Measurable.piecewise measurableSet_Ioo
  · apply Continuous.measurable
    unfold cosineTable
    fun_prop
  · exact measurable_const

def tailBound (W : Fin (N+1) → ℝ) : ℝ := max 1 (|W 0| + tailMass W)

theorem tailWeight_bounded (d : ℝ) (W : Fin (N+1) → ℝ) (x : ℝ) :
    ‖tailWeight d W x‖ ≤ tailBound W := by
  unfold tailWeight tailBound
  split_ifs
  · rw [Real.norm_eq_abs]
    have he : cosineTable d W x = (cosineTable d W x - W 0) + W 0 := by ring
    rw [he, add_comm]
    exact (abs_add_le _ _).trans ((add_le_add_right (cosineTable_abs_sub_const_le d W x) _).trans (le_max_right _ _))
  · simp

theorem tailWeight_positive_lower (d : ℝ) (W : Fin (N+1) → ℝ) :
    ∀ x, min 1 (W 0-tailMass W) ≤ tailWeight d W x := by
  intro x
  unfold tailWeight
  split_ifs
  · refine (min_le_right _ _).trans ?_
    have hn := neg_abs_le (cosineTable d W x - W 0)
    linarith [cosineTable_abs_sub_const_le d W x]
  · exact min_le_left _ _

def tailMultiplier (d : ℝ) (W : Fin (N+1) → ℝ) : GraphState →L[ℝ] GraphState :=
  evenMultiplier (tailWeight d W) (tailWeight_measurable d W) (tailWeight_even d W)
    (tailBound W) (tailWeight_bounded d W)

def onHead {d : ℝ} (hd : 0 < d)
    (B : EuclideanSpace ℝ (Fin (N+1)) →L[ℝ] EuclideanSpace ℝ (Fin (N+1))) :
    head d (N+1) →L[ℝ] head d (N+1) :=
  let repr := (cosineBasis hd (N+1)).repr.toContinuousLinearEquiv
  repr.symm.toContinuousLinearMap.comp (B.comp repr.toContinuousLinearMap)

def cellOperator {d : ℝ} (hd : 0 < d) (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1) → ℝ) : GraphState →L[ℝ] GraphState :=
  block (head d (N+1)) (onHead hd (matrixCLM (normalizedMatrix U))) (tailMultiplier d W)

/-- Real-line (L^2) preconditioner head readback. -/
theorem analyse_cellOperator {d : ℝ} (hd : 0 < d) (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ)
    (W : Fin (N+1) → ℝ) (u : GraphState) :
    analyse hd (N+1) (cellOperator hd U W u) =
      matrixCLM (normalizedMatrix U) (analyse hd (N+1) u) := by
  let R := (cosineBasis hd (N+1)).repr.toContinuousLinearEquiv
  change R ((head d (N+1)).orthogonalProjectionOnto
    (block _ (onHead hd (matrixCLM (normalizedMatrix U))) (tailMultiplier d W) u)) = _
  rw [project_block]
  change R (R.symm (matrixCLM (normalizedMatrix U) (R ((head d (N+1)).orthogonalProjectionOnto u)))) = _
  exact R.apply_symm_apply _

private theorem head_zero_off_cell {d : ℝ} {n : ℕ} (u : GraphState) (hu : u ∈ head d n) :
    ∀ᵐ x ∂volume, x ∉ Ioo (-d) d → u.1 x = 0 := by
  change u ∈ Submodule.span ℝ (Set.range (fun i : Fin n => modeL2 d i.val)) at hu
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    filter_upwards [modeL2_ae d i.val] with x hx h
    rw [hx, mode, indicator_of_notMem h]
  | zero =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))] with x hx _
    exact hx
  | add u v _ _ hu hv =>
    filter_upwards [hu, hv, Lp.coeFn_add u.1 v.1] with x hU hV hA hx
    change ((u.1 + v.1 : SpectralL2) x) = 0
    rw [hA]
    change u.1 x + v.1 x = 0
    rw [hU hx, hV hx, add_zero]
  | smul c u _ hu =>
    filter_upwards [hu, Lp.coeFn_smul c u.1] with x hU hS hx
    change ((c • u.1 : SpectralL2) x) = 0
    rw [hS]
    change c * u.1 x = 0
    rw [hU hx, mul_zero]

/-- The operator is exactly identity outside the period cell. -/
theorem cellOperator_off_cell {d : ℝ} (hd : 0 < d)
    (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ) (u : GraphState) :
    ∀ᵐ x ∂volume, x ∉ Ioo (-d) d → (cellOperator hd U W u).1 x = u.1 x := by
  let K := head d (N+1)
  let high := tailMultiplier d W u
  let a := onHead hd (matrixCLM (normalizedMatrix U)) (K.orthogonalProjectionOnto u)
  let b := K.orthogonalProjectionOnto high
  have he : cellOperator hd U W u = (a : GraphState) + (high - (b : GraphState)) := rfl
  rw [he]
  filter_upwards [head_zero_off_cell a.1 a.2, head_zero_off_cell b.1 b.2, Lp.coeFn_add a.1.1 (high-b.1).1,
    Lp.coeFn_sub high.1 b.1.1, evenMultiplier_ae (tailWeight d W) (tailWeight_measurable d W)
      (tailWeight_even d W) (tailBound W) (tailWeight_bounded d W) u]
    with x ha hb hsum hsub hM hx
  change ((a.1.1+(high-b.1).1 : SpectralL2) x) = _
  rw [hsum]
  change a.1.1 x + ((high.1-b.1.1 : SpectralL2) x) = _
  rw [hsub]
  change a.1.1 x + (high.1 x - b.1.1 x) = _
  change high.1 x = _ at hM
  rw [ha hx, hb hx, hM, tailWeight, ite_eq_right hx]
  ring

/-- Equation (25) in the signed graph coordinates. The graph domain uses
the absolute multiplier in its norm and the lifted residual keeps its sign. -/
def graphPreconditioner (s : ℝ) {d : ℝ} (hd : 0 < d)
    (U : Matrix (Fin (N+1)) (Fin (N+1)) ℚ) (W : Fin (N+1) → ℝ) : GraphState →L[ℝ] GraphState :=
  s • (realPlancherel.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((cellOperator hd U W).comp realPlancherel.symm.toContinuousLinearEquiv.toContinuousLinearMap))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
