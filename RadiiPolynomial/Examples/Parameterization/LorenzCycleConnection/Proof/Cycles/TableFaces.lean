import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.GaugeCheck

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.ReturnedFaces

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix (coord)
attribute [local irreducible] allRows headRows residualAt

theorem headRows_mode_read (v : Array GI) (gs : Array Gauge) (i : Fin 1206) :
    coord (headRows v gs (allRows v)) i.val =
      residualAt v (i.val / 603) (i.val % 3) (((i.val / 3 % 201 : Nat) : Int) - 100) := by
  have hi := i.isLt
  let n : Fin 2 := ⟨i.val / 603, by omega⟩
  let j : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  let k : Int := ((i.val / 3 % 201 : Nat) : Int) - 100
  have hk : k.natAbs ≤ 200 := by dsimp [k]; omega
  calc
    _ = coord (allRows v) (tableSlot n.val j.val k) := by
      rw [coord_get (allRows v), coord, headRows,
        Array.getElem?_append_left (by simpa only [Array.size_ofFn] using hi),
        Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
    _ = residualAt v n.val j.val k := allRows_wide_read v n j k hk

theorem headRows_gauge_read (v : Array GI) (gs : Array Gauge) (rows : Array GI) (r : Fin 2)
    (hg : gs.size = 2) :
    coord (headRows v gs rows) (1206 + r.val) = gaugeResidual v gs[r.val]! := by
  have hr : r.val < gs.size := by simpa only [hg] using r.isLt
  rw [coord, headRows, Array.getElem?_append_right (by simp)]
  simp only [Array.size_ofFn, Nat.add_sub_cancel_left, Array.getElem?_map,
    Array.getElem?_eq_some_getElem! gs r.val hr, Option.map_some, Option.getD_some]

theorem actual_gauges_size (o : Label) : (gauges o).size = 2 := by
  have hg := (tables_checked o).2.1
  unfold gauges
  cases he : gaugeResult o with
  | none => simp [he] at hg
  | some gs => simpa [he] using hg

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
