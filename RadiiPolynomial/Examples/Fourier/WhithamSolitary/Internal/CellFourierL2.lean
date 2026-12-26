import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicMultiplier
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.L2Multiplier
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Restriction to and extension from the cell in the normalized Fourier
coordinates. The factors `sqrt (2*d)` are both kept explicitly. -/

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal Interval FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

variable (d : ℝ) [hd : Fact (0 < d)]

local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

abbrev CellL2 := CircleL2 (T:=2*d)

omit hd in
private theorem circleCell_ends : -d+2*d=d := by ring

theorem lp_restrictToCell_mem (u : ComplexL2) :
    MemLp (AddCircle.liftIoc (2*d) (-d) (u : ℝ → ℂ)) 2 AddCircle.haarAddCircle :=
  ((Lp.memLp u).restrict (Ioc (-d) (-d+2*d))).memLp_liftIoc.haarAddCircle

def restrictToCell (u : ComplexL2) : CellL2 d :=
  (lp_restrictToCell_mem d u).toLp _

theorem restrictToCell_ae (u : ComplexL2) :
    (restrictToCell d u : AddCircle (2*d) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.liftIoc (2*d) (-d) u :=
  (lp_restrictToCell_mem d u).coeFn_toLp

private theorem circleVolume_le :
    (volume : Measure (AddCircle (2*d))) ≪ AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

theorem cellPullback_ae {u v : AddCircle (2*d) → ℂ}
    (h : u =ᵐ[AddCircle.haarAddCircle] v) :
    (fun x : ℝ => u (x : AddCircle (2*d))) =ᵐ[volume.restrict (Ioo (-d) d)]
      fun x => v (x : AddCircle (2*d)) := by
  have hp := ((AddCircle.measurePreserving_mk (2*d) (-d)).quasiMeasurePreserving.ae_eq_comp
    ((circleVolume_le d).ae_eq h))
  rw [circleCell_ends] at hp
  exact hp.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))

theorem restrictToCell_pullback (u : ComplexL2) :
    (fun x : ℝ => restrictToCell d u (x : AddCircle (2*d))) =ᵐ[volume.restrict (Ioo (-d) d)] u := by
  have h := cellPullback_ae d (restrictToCell_ae d u)
  apply h.trans
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx =>
    AddCircle.liftIoc_coe_apply (by rw [circleCell_ends]; exact Ioo_subset_Ioc_self hx))

theorem periodicSquare_integral (v : AddCircle (2*d) → ℂ) :
    (∫ x in Ioo (-d) d, ‖v (x : AddCircle (2*d))‖^2) =
      (2*d)*(∫ t, ‖v t‖^2 ∂AddCircle.haarAddCircle) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [show Ioc (-d) d = Ioc (-d) (-d+2*d) by (rw [circleCell_ends])]
  rw [AddCircle.integral_preimage (2*d) (-d) (fun t => ‖v t‖^2),
    AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [hd.out]), smul_eq_mul]

theorem cellL2_norm_sq (v : CellL2 d) :
    ‖v‖^2 = ∫ t, ‖v t‖^2 ∂AddCircle.haarAddCircle := by
  change lpNorm v 2 AddCircle.haarAddCircle ^ 2 = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable v)]
  norm_num [← Real.sqrt_eq_rpow, Real.rpow_two,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem norm_restrictToCell_sq (u : ComplexL2) :
    (2*d)*‖restrictToCell d u‖^2 ≤ ‖u‖^2 := by
  have h₁ := periodicSquare_integral d (restrictToCell d u)
  have h₂ : (∫ x in Ioo (-d) d, ‖restrictToCell d u (x : AddCircle (2*d))‖^2) =
      ∫ x in Ioo (-d) d, ‖u x‖^2 := by
    apply integral_congr_ae
    filter_upwards [restrictToCell_pullback d u] with x hx
    rw [hx]
  rw [h₂] at h₁
  have hB : Integrable (fun x => ‖u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hN := setIntegral_le_integral (s:=Ioo (-d) d) hB (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  rw [h₁] at hN
  rw [cellL2_norm_sq, show ‖u‖=lpNorm u 2 volume from rfl, lpNorm_two _ (Lp.aestronglyMeasurable u),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact hN

private theorem extendCell_mem (v : CellL2 d) :
    MemLp ((Ioo (-d) d).indicator (fun x : ℝ => v (x : AddCircle (2*d)))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    show Ioc (-d) d = Ioc (-d) (-d+2*d) by (rw [circleCell_ends])]
  exact (Lp.memLp v).of_haarAddCircle.comp_measurePreserving (AddCircle.measurePreserving_mk (2*d) (-d))

/-- Restriction of one period followed by extension with zero outside the cell. -/
def extendCell (v : CellL2 d) : ComplexL2 := (extendCell_mem d v).toLp _

theorem extendCell_ae (v : CellL2 d) :
    (extendCell d v : ℝ → ℂ) =ᵐ[volume]
      (Ioo (-d) d).indicator (fun x : ℝ => v (x : AddCircle (2*d))) :=
  (extendCell_mem d v).coeFn_toLp

theorem norm_extendCell_sq (v : CellL2 d) : ‖extendCell d v‖^2 = (2*d)*‖v‖^2 := by
  have hA : (∫ x, ‖extendCell d v x‖^2) = ∫ x in Ioo (-d) d, ‖v (x : AddCircle (2*d))‖^2 := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [extendCell_ae d v] with x hx
    rw [hx]
    by_cases h : x∈Ioo (-d) d <;> simp [h]
  rw [periodicSquare_integral] at hA
  rw [cellL2_norm_sq,
    show ‖extendCell d v‖=lpNorm (extendCell d v) 2 volume from rfl,
    lpNorm_two _ (Lp.aestronglyMeasurable _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact hA

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
