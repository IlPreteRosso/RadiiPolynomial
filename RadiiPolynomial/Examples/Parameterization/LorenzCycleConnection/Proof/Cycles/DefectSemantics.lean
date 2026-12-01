import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleJacobian

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleNormLemmas

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness Matrix
open scoped BigOperators Matrix
noncomputable section
attribute [local irreducible] dim

private theorem active_sum (x : Array GI) (f : Nat → GI) (js : List Nat) :
    ((js.filter fun j => decide (coord x j ≠ 0)).map fun j => f j*coord x j).sum =
      (js.map fun j => f j*coord x j).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hz : coord x j=0 <;> simp [hz] at ih ⊢ <;> rw [ih]

private theorem coord_jacColumn (v : Array GI) (g : Array Gauge) (i j : Fin dim) :
    coord (jacColumn v g j.val) i.val = jacEntry v g i.val j.val := by
  simp [coord,jacColumn,i.isLt]

private theorem coord_delta (i j : Fin dim) :
    coord (delta j.val) i.val = if i=j then -((inverseDen*jacDen:Nat):GI) else (0:GI) := by
  by_cases h : i=j
  · subst j;simp [coord,delta,i.isLt]
  · have hij : i.val ≠ j.val := fun h' => h (Fin.ext h')
    simp [coord,delta,i.isLt,h,Ne.symm hij]

private theorem range_sum (f : Nat → GI) (n : Nat) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  have hr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp [List.finRange]
  rw [←List.sum_ofFn,List.ofFn_eq_map,←hr,List.map_map]
  rfl

def Afinite (cols : Array (List Entry)) : Matrix (Fin dim) (Fin dim) ℂ :=
  fun i j => (numeratorAt (atColumn cols j.val) i.val:ℂ)/(inverseDen:ℂ)

def Jfinite (v : Array GI) (g : Array Gauge) : Matrix (Fin dim) (Fin dim) ℂ :=
  fun i j => (jacEntry v g i.val j.val:ℂ)/(jacDen:ℂ)

theorem rawColumn_eq (cols : Array (List Entry)) (v : Array GI) (g : Array Gauge) (i j : Fin dim) :
    coord (defectColumn cols v g j.val) i.val =
      (if i=j then -((inverseDen*jacDen:Nat):GI) else 0) +
      ∑ k : Fin dim, numeratorAt (atColumn cols k.val) i.val * jacEntry v g k.val j.val := by
  unfold defectColumn
  rw [coord_applyColumns]
  · rw [coord_delta,nonzeroIndices,active_sum]
    have hl : (jacColumn v g j.val).size=dim := by simp [jacColumn]
    rw [hl,range_sum]
    apply congrArg (fun t : GI => (if i=j then -((inverseDen*jacDen:Nat):GI) else 0)+t)
    apply Finset.sum_congr rfl; intro k _
    rw [coord_jacColumn]
  · simp [delta]

theorem deficit_entry (cols : Array (List Entry)) (v : Array GI) (g : Array Gauge) (i j : Fin dim) :
    (1-Afinite cols*Jfinite v g) i j =
      -((coord (defectColumn cols v g j.val) i.val:GI):ℂ)/((inverseDen:ℂ)*jacDen) := by
  rw [rawColumn_eq,Matrix.sub_apply,Matrix.mul_apply]
  simp only [Afinite,Jfinite,div_mul_div_comm,← Finset.sum_div,map_add,map_sum,map_mul]
  by_cases h : i=j
  · subst j
    simp only [Matrix.one_apply_eq,ite_true,map_neg,Nat.cast_mul]
    have hq : (inverseDen:ℂ) ≠ 0 := by norm_num [inverseDen]
    have hd : (jacDen:ℂ) ≠ 0 := by norm_num [jacDen,scale]
    field_simp
    simp only [map_mul,map_natCast]
    ring
  · simp [h];ring

def seriesWeight (i : Fin dim) := nu (headK i.val)
instance : RadiiPolynomial.PosWeight seriesWeight := ⟨fun i => by unfold seriesWeight nu;positivity⟩

theorem lower_weight (k : Int) : (weightDown k:ℝ)/(massGrid:ℝ) ≤ nu k := by
  have h := Nat.div_mul_le_self (massGrid*103^k.natAbs) (100^k.natAbs)
  have h' : (weightDown k:ℝ)*(100:ℝ)^k.natAbs ≤ (massGrid:ℝ)*(103:ℝ)^k.natAbs := by
    unfold weightDown; exact_mod_cast h
  rw [nu,div_pow,div_le_div_iff₀ (by norm_num [massGrid]) (by positivity)]
  simpa [mul_comm] using h'

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
