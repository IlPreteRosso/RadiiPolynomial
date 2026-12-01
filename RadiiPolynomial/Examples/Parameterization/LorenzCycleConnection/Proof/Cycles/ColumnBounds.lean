import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.NearColumns

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.FarColumns

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial
noncomputable section
attribute [local irreducible] windowData

private theorem wfreq_pos (o : Label) : (0:ℝ)<(windowData o).freq := by
  rw [win_freq]
  exact_mod_cast (lt_trans (show (0:ℤ)<2*(scale:ℤ) by decide +kernel) (tables_checked o).2.2.1)

theorem one_near (o : Label) (n : Fin 2) (j : Fin 3) (e : Interaction) (k : Int)
    (he : termValid (center o) n j e) (hk : k.natAbs≤200) :
    ‖signedTerm o n j e k‖ ≤ (nearCharge (windowData o) k e:ℝ)/(nearDen (windowData o):ℝ) := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have ha : (0:ℝ) < inverseDen := by norm_num [inverseDen]
  have hg : (0:ℝ) < massGrid := by norm_num [massGrid]
  have hb : (0:ℝ) < jacDen := by norm_num [jacDen,scale]
  have hf := wfreq_pos o
  have hm := he.2.2.1
  by_cases hp : 100 < (k+e.shift).natAbs
  · apply (tail_term_bound o n j e k he hp).trans
    have hw : geom (k+e.shift) ≤ ((windowData o).up (k+e.shift):ℝ)/massGrid := by
      rw [win_up _ _ (by omega)]
      exact weight_majorant _
    rw [← win_freq]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw
      (div_nonneg hs.le (mul_nonneg (by norm_num) hf.le))) (by positivity)).trans_eq
    simp only [nearCharge,ite_eq_left hp,nearDen,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  · by_cases hhead : 100 < k.natAbs
    · have ret := head_stencil_return o e k he.1 he.2.1 (by omega)
      rw [signedTerm,ite_eq_right (by omega : ¬(k.natAbs≤100 ∧ (k+e.shift).natAbs≤100)),norm_smul,norm_div,Complex.norm_natCast]
      have hz := he.2.2.2 ▸ modulus_majorant (Joff (center o) n j e.n e.component e.shift)
      apply (mul_le_mul (div_le_div_of_nonneg_right hz hb.le) ret (norm_nonneg _) (by positivity)).trans_eq
      simp only [nearCharge,ite_eq_right hp,ite_eq_left hhead,nearDen,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    · simp only [signedTerm,ite_eq_left (show k.natAbs≤100 ∧ (k+e.shift).natAbs≤100 by omega),norm_zero]
      positivity

theorem near_column (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (hk : k.natAbs≤200) :
    ‖offColumn o n j k‖ ≤ (nearThousand o:ℝ)/1000 * geom k := by
  let w:=windowData o
  let t:=(stencil (center o) n j).toList
  let charge:=nearCharge w k
  have addBound (l : List Interaction) (hv : ∀ e∈l, termValid (center o) n j e) :
      ‖(l.map (fun e => signedTerm o n j e k)).sum‖ ≤ ((l.map charge).sum:ℝ)/(nearDen w:ℝ) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
      exact (norm_add_le _ _).trans (add_le_add (one_near o n j e k (hv _ (by simp)) hk)
        (ih (fun a ha => hv _ (by simp [ha]))))
  apply (addBound t (fun e he => term_valid o n j e he)).trans
  have h:=near_checked o n j k hk
  let m:=(t.map charge).sum
  have h' : 1000*m ≤ nearThousand o*w.dn k*jacDen*inverseDen*101*w.freq := h
  have hr : (1000:ℝ)*(m:ℝ) ≤ (nearThousand o:ℝ)*(w.dn k:ℝ)*jacDen*inverseDen*101*(w.freq:ℝ) := by exact_mod_cast h'
  have hf : (0:ℝ)<w.freq := wfreq_pos o
  have hgrid : (0:ℝ)<massGrid := by norm_num [massGrid]
  have hd : (0:ℝ)<(nearDen w:ℝ) := by
    have hb : (0:ℝ)<jacDen := by norm_num [jacDen,scale]
    have ha : (0:ℝ) < inverseDen := by norm_num [inverseDen]
    unfold nearDen
    push_cast
    exact mul_pos (mul_pos (mul_pos (mul_pos hgrid hb) ha) (by norm_num)) hf
  have hw : (w.dn k:ℝ)/massGrid ≤ geom k := by
    rw [show w.dn k = weightDown k from down_at o _ (by omega)]
    exact lower_weight _
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity : 0≤(nearThousand o:ℝ)/1000))
  change (m:ℝ)/(nearDen w:ℝ) ≤ _
  rw [div_le_iff₀ hd]
  unfold nearDen
  push_cast
  calc
    (m:ℝ) ≤ (nearThousand o:ℝ)*(w.dn k:ℝ)*jacDen*inverseDen*101*(w.freq:ℝ)/1000 := by linarith only [hr]
    _ = _ := by field_simp

theorem off_column_bound (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) :
    ‖offColumn o n j k‖ ≤ (nearThousand o:ℝ)/1000 * geom k := by
  by_cases hk : k.natAbs≤200
  · exact near_column o n j k hk
  · exact far_column o n j k (by omega)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
