import RadiiPolynomial.Examples.IVP.Rotation.Chebyshev.Numbers
import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation in Chebyshev coefficients

Use the normalized coordinate `s ∈ [-1,1]`. The anchor is `(u,v)(-1) = (1,0)`
and the equations are `u' = -v/8` and `v' = u/8`. The finite defect
and the negative-slot equations identify the returned zero with
the one-sided raw zero in the pullback of the weight-two coefficient ball.
The same witness gives a physical trajectory in the radius-two ball.
We identify it with the rotation at physical time `(s+1)/8`.
-/

open RadiiPolynomial MvPolyBridge ChebyshevIVP
open scoped NNReal

namespace Rotation.Chebyshev

local instance : Fact (1 ≤ (ν : ℝ)) := ⟨by change (1 : ℝ) ≤ 2; norm_num⟩

private theorem eval_bound (t : ℝ) (ht : |t| ≤ 1) :
    ‖l1Chebyshev.evalAtCLM (ν := ν) t ht‖ ≤ 1 := by
  have h2 : (2 : ℝ) ≤ ν := le_rfl
  exact l1Chebyshev.norm_evalAtCLM_le_of_two_le h2 t ht

private theorem norm_center_le : ‖d.abar‖ ≤ (9 / 8 : ℝ) := by
  have hcap : C.centreCap = (9 / 8 : ℚ) := by decide +kernel
  simpa [hcap] using d.norm_abar_le_of_checksCentre C checks.centre

def anchor : Fin 2 → ℝ := ![1, 0]

noncomputable def field (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1 / 8, x 0 / 8]

private theorem pQ_cast : (fun i => (pQ i : ℝ)) = anchor := by
  ext i
  fin_cases i <;> norm_num [pQ, anchor]

private theorem vectorField_eq : IVP.vectorField f = field := by
  funext x i
  fin_cases i <;> norm_num [IVP.vectorField, f, field, CompPoly.evalBanach] <;> ring

abbrev OneSided := Fin 2 → l1Weighted ν
private noncomputable abbrev radius : ℝ := 1 / 4096
private noncomputable def region := Metric.closedBall d.abar radius
/-- The returned equation on bilateral storage, restricted to its certified
coefficient ball. -/
def returned (a : XCheb ν 2) : Prop := a ∈ region ∧ d.G (banachField f) anchor a = 0

/-- The full raw Chebyshev equations on one-sided storage. The region is the
pullback of the original ball under zero extension. -/
def Raw (b : OneSided) : Prop :=
  oneSidedEmbed b ∈ region ∧
    ∀ i n, chebyshevIvpCoeffs (banachField f) anchor (oneSidedEmbed b) i n = 0

noncomputable def trajectory (b : OneSided) : ℝ → Fin 2 → ℝ := x_sol (oneSidedEmbed b)

private theorem certified_return :
    (∃! a, returned a) ∧ finiteBlockMatrixNorm ν d.defect.finBlock < 1 := by
  have hd : C.Checks d.toHeadData f pQ := checks
  have h := d.certify f pQ C hd
  rw [pQ_cast] at h
  simpa only [returned, region, C, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

noncomputable def rootCorrespondence : {a // returned a} ≃ {b // Raw b} :=
  d.oneSidedRootEquiv (banachField f) anchor certified_return.2 region

theorem raw_existsUnique : ∃! b, Raw b := by
  obtain ⟨a, ha, huniq⟩ := certified_return.1
  let x : {a // returned a} := ⟨a, ha⟩
  refine ⟨(rootCorrespondence x).val, (rootCorrespondence x).property, ?_⟩
  intro b hb
  let y : {b // Raw b} := ⟨b, hb⟩
  have he : rootCorrespondence.symm y = x :=
    Subtype.ext (huniq _ (rootCorrespondence.symm y).property)
  have hy : y = rootCorrespondence x := rootCorrespondence.symm_apply_eq.mp he
  exact congrArg Subtype.val hy

theorem physical_of_raw (b : OneSided) (hb : Raw b) :
    IsSolution field anchor 2 (trajectory b) := by
  rw [← vectorField_eq]
  apply d.x_sol_isSolution_of_compPoly_of_rows_of_evalBound f anchor 1
  · exact eval_bound
  · exact hb.1
  · exact hb.2
  · change (1 : ℝ) * (‖d.abar‖ + radius) ≤ 2
    unfold radius
    linarith [norm_center_le]

theorem physical_unique_of_raw (b : OneSided) (hb : Raw b) (g : ℝ → Fin 2 → ℝ)
    (hg : IsSolution field anchor 2 g) :
    Set.EqOn (trajectory b) g (Set.Icc (-1) 1) := by
  have hx := physical_of_raw b hb
  rw [← vectorField_eq] at hx hg
  exact IsSolution.eqOn_of_compPoly hx hg

noncomputable def rotation (t : ℝ) : Fin 2 → ℝ := ![Real.cos t, Real.sin t]

private noncomputable def physicalTime (s : ℝ) : ℝ := (s + 1) / 8

private theorem rotation_solves :
    IsSolution field anchor 2 (fun s => rotation (physicalTime s)) := by
  constructor
  · ext i
    fin_cases i <;> norm_num [rotation, physicalTime, anchor]
  · apply Continuous.continuousOn
    apply continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun s : ℝ => Real.cos ((s + 1) / 8)
      fun_prop
    · change Continuous fun s : ℝ => Real.sin ((s + 1) / 8)
      fun_prop
  · intro s _
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    fin_cases i
    · change ‖Real.cos (physicalTime s)‖ ≤ 2
      rw [Real.norm_eq_abs]
      linarith [Real.abs_cos_le_one (physicalTime s)]
    · change ‖Real.sin (physicalTime s)‖ ≤ 2
      rw [Real.norm_eq_abs]
      linarith [Real.abs_sin_le_one (physicalTime s)]
  · intro s _
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_pi.mpr
    intro i
    have hs : HasDerivAt physicalTime (1 / 8) s :=
      ((hasDerivAt_id s).add_const 1).div_const 8
    fin_cases i
    · change HasDerivAt (fun s => Real.cos (physicalTime s)) (-Real.sin (physicalTime s) / 8) s
      simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
        (Real.hasDerivAt_cos (physicalTime s)).comp s hs
    · change HasDerivAt (fun s => Real.sin (physicalTime s)) (Real.cos (physicalTime s) / 8) s
      simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
        (Real.hasDerivAt_sin (physicalTime s)).comp s hs

theorem physical_time_agreement (b : OneSided) (hb : Raw b) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), trajectory b (8 * t - 1) = rotation t := by
  intro t ht
  have hs : 8 * t - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := physical_unique_of_raw b hb _ rotation_solves hs
  have htime : physicalTime (8 * t - 1) = t := by unfold physicalTime; ring
  rwa [htime] at h

theorem certified_rotation :
    ∃ b, Raw b ∧ (∀ b', Raw b' → b' = b) ∧
      IsSolution field anchor 2 (trajectory b) ∧
      (∀ g, IsSolution field anchor 2 g →
        Set.EqOn (trajectory b) g (Set.Icc (-1) 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), trajectory b (8 * t - 1) = rotation t) := by
  obtain ⟨b, hb, hu⟩ := raw_existsUnique
  exact ⟨b, hb, hu, physical_of_raw b hb, physical_unique_of_raw b hb, physical_time_agreement b hb⟩

end Rotation.Chebyshev
