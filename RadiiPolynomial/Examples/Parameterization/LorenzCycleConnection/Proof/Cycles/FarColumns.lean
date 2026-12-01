import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.FourierColumns

/-! Every Fourier input beyond twice the center cutoff has its entire
interaction stencil above the inverse head. The one stencil per component
therefore bounds all these infinitely many input columns. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
noncomputable section

private def farMass (o : Label) (e : Interaction) : Nat :=
  (windowData o).up e.shift * e.mag

private def farFactor (o : Label) (k : Int) : ℝ :=
  geom k * (scale:ℝ) / ((massGrid:ℝ)*jacDen*101*(windowData o).freq)

private theorem freq_pos (o : Label) : (0:ℝ) < (windowData o).freq := by
  rw [win_freq]
  exact_mod_cast (lt_trans (show (0:ℤ)<2*(scale:ℤ) by decide +kernel) (tables_checked o).2.2.1)

private theorem one_far (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (hk : 200<k.natAbs)
    (e : Interaction) (he : termValid (center o) n j e) :
    ‖signedTerm o n j e k‖ ≤ farFactor o k * (farMass o e:ℝ) := by
  have hm := he.2.2.1
  have hp : 100<(k+e.shift).natAbs := by omega
  have hg : geom (k+e.shift) ≤ geom k*((weightUp e.shift:ℝ)/massGrid) :=
    (geom_add k e.shift).trans (mul_le_mul_of_nonneg_left (weight_majorant _) (by unfold geom; positivity))
  have hf := freq_pos o
  have hs : (0:ℝ)≤scale := Nat.cast_nonneg _
  apply (tail_term_bound _ _ _ _ _ he hp).trans
  rw [← win_freq]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg
    (show 0≤(scale:ℝ)/(101*(windowData o).freq) by positivity)) (by positivity)).trans_eq
  unfold farFactor farMass
  rw [win_up o e.shift (by omega)]
  push_cast
  ring

private theorem list_bound {X : Type*} [SeminormedAddCommGroup X] {α : Type*}
    (v : α → X) (m : α → Nat) (c : ℝ) (l : List α)
    (h : ∀ a∈l, ‖v a‖ ≤ c*(m a:ℝ)) :
    ‖(l.map v).sum‖ ≤ c*((l.map m).sum:ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h _ (by simp)) (ih fun x hx => h _ (by simp [hx])))

theorem far_column (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) (hk : 200<k.natAbs) :
    ‖offColumn o n j k‖ ≤ (nearThousand o:ℝ)/1000 * geom k := by
  let t := (stencil (center o) n j).toList
  let mass := (t.map (farMass o)).sum
  have h : 1000*mass*scale ≤ nearThousand o*massGrid*jacDen*101*(windowData o).freq :=
    of_decide_eq_true (window_gates o n j).2.1
  have hr : (1000:ℝ)*(mass:ℝ)*(scale:ℝ) ≤
      (nearThousand o:ℝ)*(massGrid:ℝ)*(jacDen:ℝ)*101*((windowData o).freq:ℝ) := by exact_mod_cast h
  apply (list_bound _ (farMass o) (farFactor o k) t
    (fun e he => one_far o n j k hk e (term_valid o n j e he))).trans
  change farFactor o k * (mass:ℝ) ≤ _
  have hf := freq_pos o
  have hden : (0:ℝ) < (massGrid:ℝ)*jacDen*101*((windowData o).freq:ℝ) := by
    have hg : (0:ℝ)<massGrid := by norm_num [massGrid]
    have hj : (0:ℝ)<jacDen := by norm_num [jacDen,scale]
    positivity
  have hd : (scale:ℝ)*(mass:ℝ)/((massGrid:ℝ)*jacDen*101*((windowData o).freq:ℝ))
      ≤ (nearThousand o:ℝ)/1000 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith only [show (scale:ℝ)*(mass:ℝ)*1000 ≤ (nearThousand o:ℝ)*
        ((massGrid:ℝ)*jacDen*101*((windowData o).freq:ℝ)) by convert hr using 1 <;> ring]
  calc
    _ = (scale*(mass:ℝ)/((massGrid:ℝ)*jacDen*101*((windowData o).freq:ℝ))) * geom k := by
      unfold farFactor
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by unfold geom; positivity)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
