import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LineMultiplier
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Block
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def cellFrequency (d : ℝ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / d

def cellCos (d : ℝ) (k : ℤ) (x : ℝ) : ℝ := Real.cos (cellFrequency d k * x)

theorem integral_cellCos {d : ℝ} (hd : 0 < d) (k : ℤ) :
    (∫ x in Ioo (-d) d, cellCos d k x) = if k = 0 then 2*d else 0 := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hk
  · subst k
    simp [cellCos, cellFrequency]
    ring
  · have hκ : cellFrequency d k ≠ 0 := div_ne_zero
      (mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero) hd.ne'
    have hF (x : ℝ) : HasDerivAt (fun y => Real.sin (cellFrequency d k*y) / cellFrequency d k)
        (cellCos d k x) x := by
      have h := (((hasDerivAt_id x).const_mul (cellFrequency d k)).sin).div_const (cellFrequency d k)
      simpa [cellCos, mul_div_cancel_right₀ _ hκ] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (by unfold cellCos; exact (by fun_prop : Continuous fun x => Real.cos (cellFrequency d k * x)).intervalIntegrable _ _)]
    have he : cellFrequency d k * d = (k : ℝ) * Real.pi := div_mul_cancel₀ _ hd.ne'
    rw [he, mul_neg, he, Real.sin_neg, Real.sin_int_mul_pi]
    ring

theorem cellCos_product (d : ℝ) (i j : ℤ) (x : ℝ) :
    cellCos d i x * cellCos d j x =
      (cellCos d (i+j) x + cellCos d (i-j) x) / 2 := by
  have h₁ : cellFrequency d (i+j) * x = cellFrequency d i*x + cellFrequency d j*x := by
    simp [cellFrequency, add_mul, add_div]
  have h₂ : cellFrequency d (i-j) * x = cellFrequency d i*x - cellFrequency d j*x := by
    simp [cellFrequency, sub_mul, sub_div]
  simp only [cellCos, h₁, h₂, Real.cos_add, Real.cos_sub]
  ring

private theorem cellCos_integrable (d : ℝ) (k : ℤ) :
    IntegrableOn (cellCos d k) (Ioo (-d) d) volume :=
  (show Continuous (cellCos d k) by unfold cellCos; fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem integral_cellCos_product {d : ℝ} (hd : 0 < d) (i j : ℕ) :
    (∫ x in Ioo (-d) d, cellCos d i x * cellCos d j x) =
      if i = j then (if i = 0 then 2*d else d) else 0 := by
  simp_rw [cellCos_product]
  rw [integral_div, integral_add (cellCos_integrable d _) (cellCos_integrable d _),
    integral_cellCos hd, integral_cellCos hd]
  by_cases hij : i = j
  · subst j
    simp only [sub_self, ↓reduceIte]
    by_cases hi : i = 0
    · subst i
      simp [two_mul]
    · have h : (i : ℤ) + i ≠ 0 := by omega
      simp [h, hi]
  · have h₁ : (i : ℤ) + j ≠ 0 := by omega
    have h₂ : (i : ℤ) - j ≠ 0 := by omega
    simp [hij, h₁, h₂]

def cellScale (d : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (if n = 0 then 2*d else d))⁻¹

def mode (d : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Ioo (-d) d).indicator (fun x => cellScale d n * cellCos d n x)

private theorem mode_even (d : ℝ) (n : ℕ) : Function.Even (mode d n) := by
  intro x
  have he : -x ∈ Ioo (-d) d ↔ x ∈ Ioo (-d) d := by
    simp only [mem_Ioo]
    constructor <;> (intro h; constructor <;> linarith [h.1,h.2])
  by_cases hx : x ∈ Ioo (-d) d
  · rw [mode, indicator_of_mem (he.2 hx), indicator_of_mem hx]
    simp [cellCos, mul_neg, Real.cos_neg]
  · rw [mode, indicator_of_notMem (fun h => hx (he.1 h)), indicator_of_notMem hx]

private theorem mode_mem (d : ℝ) (n : ℕ) : MemLp (mode d n) 2 volume := by
  have hfinite : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-d) d)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hc : Continuous (fun x => cellScale d n * cellCos d n x) := by
    unfold cellCos
    fun_prop
  have hM : MemLp (fun x => cellScale d n * cellCos d n x) 2
      ((volume : Measure ℝ).restrict (Ioo (-d) d)) := by
    apply (memLp_const ‖cellScale d n‖).mono' hc.aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul]
    have hcos : ‖cellCos d n x‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    exact (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans_eq (mul_one _)
  exact (memLp_indicator_iff_restrict nullMeasurableSet_Ioo).2 hM

def modeL2 (d : ℝ) (n : ℕ) : GraphState :=
  ofEven (mode d n) (mode_mem d n) (Filter.Eventually.of_forall (mode_even d n))

theorem modeL2_ae (d : ℝ) (n : ℕ) :
    (fun x => (modeL2 d n).1 x) =ᵐ[volume] mode d n :=
  ofEven_ae ..

theorem mode_inner {d : ℝ} (hd : 0 < d) (i j : ℕ) :
    ⟪modeL2 d i, modeL2 d j⟫ = if i = j then 1 else 0 := by
  change ⟪(modeL2 d i).1, (modeL2 d j).1⟫ = _
  rw [MeasureTheory.L2.inner_def]
  have he : (∫ x, ⟪(modeL2 d i).1 x, (modeL2 d j).1 x⟫) = ∫ x,
      (Ioo (-d) d).indicator (fun x => (cellScale d i * cellScale d j) *
        (cellCos d i x * cellCos d j x)) x := by
    apply integral_congr_ae
    filter_upwards [modeL2_ae d i, modeL2_ae d j] with x hi hj
    rw [Real.inner_apply, hi, hj]
    by_cases hx : x ∈ Ioo (-d) d
    · simp only [mode, indicator_of_mem hx]
      ring
    · simp [mode, indicator_of_notMem hx]
  rw [he, integral_indicator measurableSet_Ioo, integral_const_mul, integral_cellCos_product hd]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, cellScale]
    have hp : 0 < (if i = 0 then 2*d else d) := by split_ifs <;> positivity
    have hz := (Real.sqrt_pos.2 hp).ne'
    rw [show (Real.sqrt (if i = 0 then 2*d else d))⁻¹ *
        (Real.sqrt (if i = 0 then 2*d else d))⁻¹ =
        ((Real.sqrt (if i = 0 then 2*d else d)) ^ 2)⁻¹ by rw [← pow_two, inv_pow],
      Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp [hij]

def head (d : ℝ) (n : ℕ) : Submodule ℝ GraphState :=
  Submodule.span ℝ (Set.range (fun i : Fin n => modeL2 d i.val))

instance (d : ℝ) (n : ℕ) : FiniteDimensional ℝ (head d n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

def headMode (d : ℝ) {n : ℕ} (i : Fin n) : head d n :=
  ⟨modeL2 d i.val, Submodule.subset_span (Set.mem_range_self i)⟩

def cosineBasis {d : ℝ} (hd : 0 < d) (n : ℕ) : OrthonormalBasis (Fin n) ℝ (head d n) :=
  OrthonormalBasis.mk
    (v := headMode d)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      change ⟪modeL2 d i.val, modeL2 d j.val⟫ = _
      rw [mode_inner hd]
      simp only [Fin.val_inj])
    (by
      rw [top_le_iff]
      apply Submodule.map_injective_of_injective (head d n).injective_subtype
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      rfl)

@[simp]
theorem cosineBasis_apply {d : ℝ} (hd : 0 < d) {n : ℕ} (i : Fin n) :
    cosineBasis hd n i = headMode d i :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

def analyse {d : ℝ} (hd : 0 < d) (n : ℕ) : GraphState →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (cosineBasis hd n).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (head d n).orthogonalProjectionOnto

theorem analyse_apply {d : ℝ} (hd : 0 < d) {n : ℕ} (u : GraphState) (i : Fin n) :
    analyse hd n u i = ⟪modeL2 d i.val, u⟫ := by
  change (cosineBasis hd n).repr ((head d n).orthogonalProjectionOnto u) i = _
  rw [OrthonormalBasis.repr_apply_apply, cosineBasis_apply]
  change ⟪modeL2 d i.val, (head d n).starProjection u⟫ = _
  rw [← (head d n).inner_starProjection_left_eq_right]
  have hp : (head d n).starProjection (modeL2 d i.val) = modeL2 d i.val :=
    (head d n).starProjection_eq_self_iff.2 (headMode d i).2
  rw [hp]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
