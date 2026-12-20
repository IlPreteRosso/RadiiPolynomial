import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleIndex

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleWindows

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectSemantics

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section

def inputCaps : Array Nat := Array.ofFn fun i : Fin dim => weightUp (headK i.val)
def decoded (o : Label) := packetColumns dim (chunks o)

theorem decoded_size (o : Label) : (decoded o).size=dim := by
  have h : (readChunks dim (chunks o)).map Array.size = some dim := (tables_checked o).2.2.2.2.2
  cases he : readChunks dim (chunks o) with
  | none => simp [he] at h
  | some a => simpa [decoded,packetColumns,he] using (show a.size=dim by simpa [he] using h)

theorem cap_at (o : Label) (j : Fin dim) :
    (windowData o).caps[j.val]! = capA inputCaps (atColumn (decoded o) j.val) := by
  have hj : j.val < (decoded o).size := (decoded_size o).symm ▸ j.isLt
  change ((decoded o).map (capA inputCaps))[j.val]! = capA inputCaps ((decoded o)[j.val]!)
  simp [hj]

theorem down_at (o : Label) (k : Int) (h : k.natAbs≤300) :
    (windowData o).dn k = weightDown k := by
  have hi : (k+300).toNat < 601 := by omega
  have hk : (((k+300).toNat:Int)-300)=k := by omega
  have hm : max (k+300) 0 - 300 = k := by omega
  simp [Window.dn,windowData,hi,hm]

theorem cap_checked (o : Label) (j : Fin dim) :
    capA inputCaps (atColumn (decoded o) j.val) * max 1 (headK j.val).natAbs ≤
      weakC o * inverseDen * weightDown (headK j.val) := by
  have hh := (window_gates o 0 0).1
  have h := of_decide_eq_true (List.all_eq_true.mp hh j.val (List.mem_range.mpr j.isLt))
  rw [cap_at o j,down_at o _ ((headK_range j).trans (by decide))] at h
  exact h

def entryVector (e : Entry) : State :=
  if hi : e.row<dim then lpOneAlg.single (slotOf ⟨e.row,hi⟩) ((gaussian e:ℂ)/(inverseDen:ℂ))
  else 0

def embedded (xs : List Entry) : State := (xs.map entryVector).sum

private theorem normalized_entry (k : Int) (z : GI) :
    ‖(z:ℂ)/(inverseDen:ℂ)‖*nu k ≤
      ((weightUp k * ceilMod z : Nat):ℝ)/((massGrid*inverseDen:Nat):ℝ) := by
  have hg : (0:ℝ) < massGrid := by norm_num [massGrid]
  have ha : (0:ℝ) < inverseDen := by norm_num [inverseDen]
  rw [norm_div,Complex.norm_natCast]
  calc
    _ ≤ ((ceilMod z:ℝ)/inverseDen)*((weightUp k:ℝ)/massGrid) :=
      mul_le_mul (div_le_div_of_nonneg_right (modulus_majorant z) ha.le) (weight_majorant k)
        (by unfold nu;positivity) (by positivity)
    _ = _ := by push_cast;ring

theorem embedded_le (xs : List Entry) :
    ‖embedded xs‖ ≤ (capA inputCaps xs:ℝ)/((massGrid*inverseDen:Nat):ℝ) := by
  induction xs with
  | nil => simp [embedded,capA]
  | cons e xs ih =>
    change ‖entryVector e + embedded xs‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    have he : ‖entryVector e‖ ≤ ((inputCaps[e.row]! * ceilMod (gaussian e):Nat):ℝ)/
        ((massGrid*inverseDen:Nat):ℝ) := by
      unfold entryVector
      split
      next hi =>
        rw [lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight,w_slot]
        simpa [inputCaps,hi] using normalized_entry (headK e.row) (gaussian e)
      next _ => simp only [norm_zero];exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    apply (add_le_add he ih).trans_eq
    unfold capA
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]

theorem embedded_cap (o : Label) (j : Fin dim) :
    ‖embedded (atColumn (decoded o) j.val)‖ ≤ (weakC o:ℝ) * weak (slotOf j) := by
  apply (embedded_le _).trans
  have c := cap_checked o j
  have hh : (capA inputCaps (atColumn (decoded o) j.val):ℝ) *
      ((max 1 (headK j.val).natAbs:Nat):ℝ) ≤ (weakC o:ℝ)*inverseDen*(weightDown (headK j.val):ℝ) := by
    exact_mod_cast c
  have hg : (0:ℝ) < massGrid := by norm_num [massGrid]
  have ha : (0:ℝ) < inverseDen := by norm_num [inverseDen]
  have hd : (0:ℝ)<((max 1 (headK j.val).natAbs:Nat):ℝ) := by positivity
  rw [weak,w_slot,degree_slot]
  have bound := div_le_div_of_nonneg_right (lower_weight (headK j.val)) hd.le
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (weakC o)))
  push_cast
  field_simp
  push_cast at hh
  linarith only [hh,mul_comm (weakC o:ℝ) (inverseDen:ℝ)]

def tailCoefficient (o : Label) : Slot → ℂ
  | .mode n _ k => (tailSymbol (center o) n.val k)⁻¹
  | _ => 0

def returnColumn (o : Label) (p : Slot) : State :=
  match indexOf p with
  | some j => embedded (atColumn (decoded o) j.val)
  | none => lpOneAlg.single p (tailCoefficient o p)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
