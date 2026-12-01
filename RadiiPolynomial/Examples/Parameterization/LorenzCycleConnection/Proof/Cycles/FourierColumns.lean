import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleReturn

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section

def termValid (v : Array GI) (n j : Nat) (e : Interaction) : Prop :=
  e.n < 2 ∧ e.component < 3 ∧ e.shift.natAbs ≤ 100 ∧
    ceilMod (Joff v n j e.n e.component e.shift) = e.mag
instance (v : Array GI) (n j : Nat) (e : Interaction) : Decidable (termValid v n j e) := by
  unfold termValid;infer_instance

def allStencilsValid (o : Label) : Bool :=
  let v:=center o
  (List.range 2).all fun n => (List.range 3).all fun j =>
    (stencil v n j).toList.all fun e => decide (termValid v n j e)

theorem numberTables (o : Label) : allStencilsValid o = true := by
  cases o <;> native_decide

theorem term_valid (o : Label) (n : Fin 2) (j : Fin 3) (e : Interaction)
    (he : e ∈ (stencil (center o) n.val j.val).toList) : termValid (center o) n j e := by
  have h := numberTables o
  unfold allStencilsValid at h
  have hn := List.all_eq_true.mp h n.val (List.mem_range.mpr n.isLt)
  have hj := List.all_eq_true.mp hn j.val (List.mem_range.mpr j.isLt)
  exact of_decide_eq_true (List.all_eq_true.mp hj e he)

def outputSlot (e : Interaction) (k : Int) : Slot :=
  .mode ⟨e.n%2,Nat.mod_lt _ (by decide)⟩ ⟨e.component%3,Nat.mod_lt _ (by decide)⟩ (k+e.shift)

def signedTerm (o : Label) (n : Fin 2) (j : Fin 3) (e : Interaction) (k : Int) : State :=
  if k.natAbs≤100 ∧ (k+e.shift).natAbs≤100 then 0
  else ((Joff (center o) n j e.n e.component e.shift:ℂ)/(jacDen:ℂ)) • returnColumn o (outputSlot e k)

def offColumn (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) : State :=
  ((stencil (center o) n j).toList.map fun e => signedTerm o n j e k).sum

theorem win_freq (o : Label) : ((windowData o).freq:ℝ) = (frequency (center o):ℝ) := by
  have h : 0 ≤ frequency (center o) := (le_of_lt (lt_trans (show (0:ℤ)<2*(scale:ℤ) by decide +kernel) (tables_checked o).2.2.1))
  change ((frequency (center o)).toNat : ℝ) = _
  exact_mod_cast Int.toNat_of_nonneg h

theorem win_up (o : Label) (k : Int) (h : k.natAbs≤300) :
    (windowData o).up k = weightUp k := by
  have hi : (k+300).toNat < 601 := by omega
  have hm : max (k+300) 0 - 300 = k := by omega
  simp [Window.up,windowData,hi,hm]

private theorem positive_omega (o : Label) : 0 < frequency (center o) :=
  lt_trans (show (0:ℤ)<2*(scale:ℤ) by decide +kernel) (tables_checked o).2.2.1

theorem tail_return_bound (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (hk : 100<k.natAbs) :
    ‖returnColumn o (.mode n j k)‖ ≤ geom k * ((scale:ℝ)/(101*(frequency (center o):ℝ))) := by
  have hf : (0:ℝ)<frequency (center o) := by exact_mod_cast positive_omega o
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have h101 : (101:ℝ) ≤ k.natAbs := by exact_mod_cast (show 101≤k.natAbs by omega)
  have hl : 101*(frequency (center o):ℝ)/scale ≤ ‖tailSymbol (center o) n k‖ :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h101 hf.le) hs.le)
      (imag_lower (center o) n k (positive_omega o))
  rw [returnColumn,index_none_mode.mpr hk,lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight]
  simp only [tailCoefficient,norm_inv,w]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (w_pos (.mode n j k)).le
  calc
    _ ≤ (101*(frequency (center o):ℝ)/scale)⁻¹ :=
      inv_anti₀ (by positivity) hl
    _ = _ := by rw [inv_div]

theorem tail_term_bound (o : Label) (n : Fin 2) (j : Fin 3) (e : Interaction) (k : Int)
    (h : termValid (center o) n j e) (ht : 100<(k+e.shift).natAbs) :
    ‖signedTerm o n j e k‖ ≤ (e.mag:ℝ)/(jacDen:ℝ) *
      (geom (k+e.shift) * ((scale:ℝ)/(101*(frequency (center o):ℝ)))) := by
  rw [signedTerm,ite_eq_right (by omega : ¬(k.natAbs≤100 ∧ (k+e.shift).natAbs≤100)),norm_smul,norm_div,Complex.norm_natCast]
  apply mul_le_mul _ (tail_return_bound _ _ _ _ ht) (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right (h.2.2.2 ▸ modulus_majorant _) (Nat.cast_nonneg _)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
