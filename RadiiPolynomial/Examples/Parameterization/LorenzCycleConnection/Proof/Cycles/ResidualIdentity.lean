import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ModeFaces

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ScalarFaces

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.TableFaces

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix (coord numeratorAt atColumn)
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim scale residualDen center gauges centerState allRows headRows

theorem raw_head_center (o : Label) (i : Fin dim) :
    lpOneAlg.toRealSeq (lorenzRows o (centerState o)) (slotOf i) =
      (coord (dataFor o).rhs i.val : ℂ)/(residualDen:ℂ) := by
  rw [data_rhs]
  have hid : i.val<1208 := by simpa only [dim] using i.isLt
  by_cases hi : i.val<1206
  · have hn : i.val/603<2 := by omega
    rw [headRows_mode_read (center o) (gauges o) ⟨i.val,hi⟩]
    simp only [slotOf,ite_eq_left hi,Nat.mod_eq_of_lt hn]
    exact mode_rows_center o _ _ _
  · have hcases : i.val=1206 ∨ i.val=1207 := by omega
    rcases hcases with h | h
    · have he : i=(⟨1206,by decide +kernel⟩:Fin dim) := Fin.ext h
      subst i
      have hg:=headRows_gauge_read (center o) (gauges o) (allRows (center o)) 0 (actual_gauges_size o)
      change coord (headRows (center o) (gauges o) (allRows (center o))) 1206 = _ at hg
      rw [hg]
      exact frequency_rows_center o
    · have he : i=(⟨1207,by decide +kernel⟩:Fin dim) := Fin.ext h
      subst i
      have hg:=headRows_gauge_read (center o) (gauges o) (allRows (center o)) 1 (actual_gauges_size o)
      change coord (headRows (center o) (gauges o) (allRows (center o))) 1207 = _ at hg
      rw [hg]
      exact rate_rows_center o

private theorem range_complex_sum (f : Nat → ℂ) (n : Nat) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  have hr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp [List.finRange]
  rw [←List.sum_ofFn,List.ofFn_eq_map,←hr,List.map_map]
  rfl

/-- The exact hY equality, with both scalar gauges and the complete doubled Fourier box. -/
theorem actual_returned_residual (o : Label) :
    fullReturn o (lorenzRows o (centerState o)) = (dataFor o).returned := by
  apply lpOneAlg.ext_toRealSeq
  funext p
  cases hp : indexOf p with
  | some i =>
    have he:=slot_index hp
    rw [←he,return_head_row,returned_head_coeff,data_cols,matrixRow,range_complex_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [raw_head_center]
    rfl
  | none =>
    cases p with
    | frequency | rate => simp [indexOf] at hp
    | mode n j k =>
      have ho : 100<k.natAbs := index_none_mode.mp hp
      rw [return_tail_row o _ hp,mode_rows_center]
      by_cases hk : k.natAbs≤200
      · rw [returned_tail_coeff _ n j k ho hk,data_rows,allRows_wide_read _ n j k hk,data_center]
        simp only [tailCoefficient,div_eq_mul_inv,mul_comm]
      · have hout : 200<k.natAbs := by omega
        rw [returned_outside_coeff _ n j k hout,residual_outside _ _ _ _ hout]
        simp

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
