import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectSemantics

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectAll

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
open scoped BigOperators Matrix
noncomputable section
attribute [local irreducible] dim

private theorem mag_one (z : GI) : ‖(z:ℂ)‖ ≤ (z.re.natAbs+z.im.natAbs : Nat) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  simp

private theorem weighted_one (k : Int) (z : GI) :
    ‖-(z:ℂ)/((inverseDen:ℂ)*jacDen)‖ * nu k ≤
      ((weightUp k*(z.re.natAbs+z.im.natAbs):Nat):ℝ)/((massGrid*inverseDen*jacDen:Nat):ℝ) := by
  have hd : (0:ℝ) < jacDen := by norm_num [jacDen,scale]
  have hg : (0:ℝ) < massGrid := by norm_num [massGrid]
  have ha : (0:ℝ) < inverseDen := by norm_num [inverseDen]
  rw [norm_div,norm_neg,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (((z.re.natAbs+z.im.natAbs:Nat):ℝ)/((inverseDen:ℝ)*jacDen))*((weightUp k:ℝ)/massGrid) := by
      apply mul_le_mul _ (weight_majorant _) (by unfold nu;positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mag_one _) (by positivity)
    _ = _ := by push_cast;ring

private theorem mass_as_sum (e : Array GI) :
    (((List.finRange dim).map fun i =>
      (Array.ofFn fun j : Fin dim => weightUp (headK j.val))[i.val]! *
      ((coord e i.val).re.natAbs+(coord e i.val).im.natAbs)).sum : ℝ) =
    ∑ i : Fin dim, ((weightUp (headK i.val)*((coord e i.val).re.natAbs+(coord e i.val).im.natAbs):Nat):ℝ) := by
  rw [←List.sum_ofFn,List.ofFn_eq_map]
  simp [Nat.cast_list_sum,List.map_map,Function.comp_def]

theorem column_defect_le (cols : Array (List Entry)) (v : Array GI) (g : Array Gauge) (j : Fin dim) :
    ∑ i, ‖(1-Afinite cols*Jfinite v g) i j‖ * seriesWeight i ≤
    (defectMass cols v g (Array.ofFn fun i : Fin dim => weightUp (headK i.val)) j.val : ℝ) /
      ((massGrid*inverseDen*jacDen:Nat):ℝ) := by
  rw [defectMass,mass_as_sum,Finset.sum_div]
  apply Finset.sum_le_sum;intro i _
  rw [deficit_entry]
  exact weighted_one _ _

private theorem use_cap (a : Nat) (k : Int)
    (h : a*1000 ≤ weightDown k*inverseDen*jacDen) :
    (a:ℝ)/((massGrid*inverseDen*jacDen:Nat):ℝ) ≤ (1/1000:ℝ)*nu k := by
  have ha : (0:ℝ) < inverseDen := by norm_num [inverseDen]
  have hd : (0:ℝ) < jacDen := by norm_num [jacDen,scale]
  have hg : (0:ℝ) < massGrid := by norm_num [massGrid]
  have hh : (a:ℝ)*1000 ≤ (weightDown k:ℝ)*inverseDen*jacDen := by exact_mod_cast h
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower_weight k) (by norm_num : (0:ℝ) ≤ 1/1000))
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh hg.le]

def returnHead (o : Label) :=
  Afinite (packetColumns dim (chunks o))
def derivativeHead (o : Label) := Jfinite (center o) (gauges o)

theorem finite_derivative_defect (o : Label) :
    ‖ContinuousLinearMap.id ℂ (Head seriesWeight) -
      (matrixCLM seriesWeight seriesWeight (returnHead o)).comp
        (matrixCLM seriesWeight seriesWeight (derivativeHead o))‖ ≤ 1/1000 := by
  rw [←matrixCLM_one,←matrixCLM_mul,←matrixCLM_sub]
  apply norm_matrixCLM_le _ _ _ (by norm_num)
  intro j
  exact (column_defect_le _ _ _ _).trans (use_cap _ _ (every_finite_defect_column o j))

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
