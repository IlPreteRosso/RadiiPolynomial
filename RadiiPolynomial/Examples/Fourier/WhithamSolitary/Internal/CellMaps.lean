import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelLocalization

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

variable (d : ℝ) [hd : Fact (0 < d)]
local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

theorem restrictToCell_pullback_faithful {u v : CellL2 d}
    (h : (fun x : ℝ => u (x : AddCircle (2*d))) =ᵐ[volume.restrict (Ioo (-d) d)]
      fun x => v (x : AddCircle (2*d))) : u = v := by
  apply Lp.ext
  have hD : -d+2*d=d := by ring
  let μ := (volume : Measure (AddCircle (2*d)))
  change _ =ᵐ[AddCircle.haarAddCircle] _
  have hw : AddCircle.haarAddCircle ≪ μ := by
    unfold μ
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.AbsolutelyContinuous.rfl.smul_right (by
      exact ENNReal.ofReal_ne_zero_iff.2 (by linarith [hd.out]))
  apply hw.ae_eq
  let mk := (fun x : ℝ => (x : AddCircle (2*d)))
  have hp : MeasurePreserving mk (volume.restrict (Ioo (-d) d)) μ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,show Ioc (-d) d=Ioc (-d) (-d+2*d) from congrArg (Ioc (-d)) hD.symm]
    exact AddCircle.measurePreserving_mk (2*d) (-d)
  have ha : μ ≪ AddCircle.haarAddCircle := by
    dsimp [μ]
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hu := (Lp.aestronglyMeasurable u).mono_ac ha
  have hv := (Lp.aestronglyMeasurable v).mono_ac ha
  have hmU := hp.quasiMeasurePreserving.ae_eq_comp hu.ae_eq_mk
  have hmV := hp.quasiMeasurePreserving.ae_eq_comp hv.ae_eq_mk
  have h' := hmU.symm.trans (h.trans hmV)
  have he := (ae_map_iff hp.measurable.aemeasurable
      (hu.stronglyMeasurable_mk.measurableSet_eq_fun hv.stronglyMeasurable_mk)).2 h'
  have hμ : μ ≪ (volume.restrict (Ioo (-d) d)).map mk := hp.map_eq.symm.absolutelyContinuous
  exact hu.ae_eq_mk.trans ((hμ.ae_eq he).trans hv.ae_eq_mk.symm)

def restrictCellCLM : ComplexL2 →L[ℂ] CellL2 d := by
  let C := Real.sqrt ((2*d)⁻¹)
  have hD : 0 < 2*d := by linarith [hd.out]
  have hA (u v : ComplexL2) : restrictToCell d (u+v) = restrictToCell d u+restrictToCell d v := by
    apply restrictToCell_pullback_faithful d
    filter_upwards [restrictToCell_pullback d (u+v),restrictToCell_pullback d u,
      restrictToCell_pullback d v,cellPullback_ae d (Lp.coeFn_add (restrictToCell d u) (restrictToCell d v)),
      (Lp.coeFn_add u v).filter_mono (ae_mono Measure.restrict_le_self)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,h₅]
    change u x+v x = restrictToCell d u (x:AddCircle (2*d))+restrictToCell d v (x:AddCircle (2*d))
    rw [h₂,h₃]
  have hS (c : ℂ) (u : ComplexL2) : restrictToCell d (c • u) = c • restrictToCell d u := by
    apply restrictToCell_pullback_faithful d
    filter_upwards [restrictToCell_pullback d (c • u),restrictToCell_pullback d u,
      cellPullback_ae d (Lp.coeFn_smul c (restrictToCell d u)),
      (Lp.coeFn_smul c u).filter_mono (ae_mono Measure.restrict_le_self)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₃,h₄]
    change c*u x = c*restrictToCell d u (x:AddCircle (2*d))
    rw [h₂]
  let M : ComplexL2 →ₗ[ℂ] CellL2 d :=
    { toFun := restrictToCell d, map_add' := hA, map_smul' := hS }
  refine M.mkContinuous C (fun u => ?_)
  change ‖restrictToCell d u‖ ≤ C * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold C; positivity)).1
  unfold C
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.2 hD.le)]
  exact (le_inv_mul_iff₀ hD).2 (norm_restrictToCell_sq d u)

theorem extendCell_smul (c : ℂ) (u : CellL2 d) :
    extendCell d (c • u) = c • extendCell d u := by
  apply Lp.ext
  have he := cellPullback_ae d (Lp.coeFn_smul c u)
  have hh := (ae_restrict_iff' measurableSet_Ioo).1 he
  filter_upwards [extendCell_ae d (c • u),extendCell_ae d u,Lp.coeFn_smul c (extendCell d u),hh] with x h₁ h₂ h₃ h₄
  rw [h₃]
  change extendCell d (c • u) x = c*extendCell d u x
  rw [h₁,h₂]
  by_cases hx : x∈Ioo (-d) d
  · rw [indicator_of_mem hx,indicator_of_mem hx,h₄ hx]
    rfl
  · simp [hx]

def extendCellCLM : CellL2 d →L[ℂ] ComplexL2 := by
  have hD : 0 < 2*d := by linarith [hd.out]
  apply LinearMap.mkContinuous (C:=Real.sqrt (2*d))
    ({ toFun := extendCell d, map_add' := ?_, map_smul' := extendCell_smul d } : _ →ₗ[ℂ] _)
  · intro v
    change ‖extendCell d v‖ ≤ Real.sqrt (2*d)*‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_extendCell_sq,mul_pow,Real.sq_sqrt hD.le]
  · intro u v
    have h := extendCell_sub d (u+v) v
    rw [add_sub_cancel_right] at h
    exact eq_add_of_sub_eq (Eq.symm h)

theorem windowMult_extend_restrict (v : ℝ → ℂ) (hv : Measurable v)
    (V : ℝ) (hV₀ : 0 ≤ V) (hV : ∀ x, ‖v x‖≤V) (u : ComplexL2) :
    windowMult d v hv V hV₀ hV (extendCell d (restrictToCell d u)) =
      windowMult d v hv V hV₀ hV u := by
  have he := (ae_restrict_iff' measurableSet_Ioo).1 (restrictToCell_pullback d u)
  apply Lp.ext
  filter_upwards [he, extendCell_ae d (restrictToCell d u),
    mulOperator_coeff (windowWeight d v) (windowWeight_measurable d hv) V hV₀
      (windowWeight_norm_le d hV₀ hV) (extendCell d (restrictToCell d u)),
    mulOperator_coeff (windowWeight d v) (windowWeight_measurable d hv) V hV₀
      (windowWeight_norm_le d hV₀ hV) u] with x h₀ h₁ h₂ h₃

  unfold windowMult
  rw [h₂,h₃,h₁]
  by_cases hx : x∈Ioo (-d) d <;> simp [windowWeight,hx,h₀]

def cellAtCLM (w : ℝ → ℂ) (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖≤W) :
    ComplexL2 →L[ℂ] ComplexL2 :=
  (extendCellCLM d).comp ((periodicMultiplier (fun k => w ((k:ℝ)/(2*d))) W hW₀
      (fun _k => hW _)).comp (restrictCellCLM d))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
