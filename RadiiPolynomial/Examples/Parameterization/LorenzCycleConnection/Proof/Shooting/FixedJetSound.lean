import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FixedJetNumeric

/-! Soundness of the native integers as real intervals. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.FixedInterval

def Contains (I : FixedInterval) (x : ℝ) : Prop := I.toQ.Contains x

private theorem scale_pos : 0<scale := by norm_num [scale]

theorem ofQ_contains {I : QInterval} {x : ℝ} (h : I.Contains x) :
    (ofQ I).Contains x := by
  have he (J : QInterval) : (ofQ J).toQ=gridInterval J := by
    change QInterval.mk _ _ = QInterval.mk _ _
    have hs : (scale:ℚ)=gridScale := by norm_num [scale,gridScale]
    simp only [ofQ,hs]
  rw [Contains,he]
  exact gridInterval_contains h

theorem point_contains (q : ℚ) : (point q).Contains (q:ℝ) :=
  ofQ_contains (QInterval.point_contains q)

theorem add_contains {X Y : FixedInterval} {x y : ℝ} (hx : X.Contains x) (hy : Y.Contains y) :
    (add X Y).Contains (x+y) := by
  change X.toQ.Contains x at hx
  change Y.toQ.Contains y at hy
  unfold Contains QInterval.Contains toQ add at *
  push_cast at *
  simp only [add_div]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_contains {X Y : FixedInterval} {x y : ℝ} (hx : X.Contains x) (hy : Y.Contains y) :
    (sub X Y).Contains (x-y) := by
  change X.toQ.Contains x at hx
  change Y.toQ.Contains y at hy
  unfold Contains QInterval.Contains toQ sub at *
  push_cast at *
  simp only [sub_div]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

private theorem quotient_lower (x : ℤ) :
    ((x/scale:ℤ):ℝ)/(scale:ℝ) ≤ (x:ℝ)/(scale:ℝ)^2 := by
  have hS : (0:ℝ)<scale := by exact_mod_cast scale_pos
  have he : ((x/scale:ℤ):ℝ)*(scale:ℝ) ≤ x := by
    exact_mod_cast Int.ediv_mul_le x scale_pos.ne'
  calc
    _ ≤ ((x:ℝ)/(scale:ℝ))/(scale:ℝ) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hS).mpr he) hS.le
    _ = _ := by rw [div_div,pow_two]

private theorem quotient_upper (x : ℤ) :
    (x:ℝ)/(scale:ℝ)^2 ≤ (((-((-x)/scale)):ℤ):ℝ)/(scale:ℝ) := by
  simpa only [Int.cast_neg,neg_div,neg_neg] using neg_le_neg (quotient_lower (-x))

theorem mul_contains {X Y : FixedInterval} {x y : ℝ} (hx : X.Contains x) (hy : Y.Contains y) :
    (mul X Y).Contains (x*y) := by
  have H := QInterval.mul_contains (a := X.toQ) (b := Y.toQ) hx hy
  let mn : ℤ := min (min (X.lo*Y.lo) (X.lo*Y.hi)) (min (X.hi*Y.lo) (X.hi*Y.hi))
  let mx : ℤ := max (max (X.lo*Y.lo) (X.lo*Y.hi)) (max (X.hi*Y.lo) (X.hi*Y.hi))
  have hr : (mn:ℝ)/(scale:ℝ)^2 ≤ x*y ∧ x*y ≤ (mx:ℝ)/(scale:ℝ)^2 := by
    have hS : 0 ≤ (scale:ℝ)^2 := sq_nonneg _
    have hm (a b : ℤ) : (a:ℝ)/(scale:ℝ)*((b:ℝ)/(scale:ℝ)) =
        ((a*b:ℤ):ℝ)/(scale:ℝ)^2 := by
      rw [Int.cast_mul,div_mul_div_comm,pow_two]
    simpa only [mn,mx,QInterval.Contains,QInterval.mul,toQ,Rat.cast_min,Rat.cast_max,Rat.cast_mul,
      Rat.cast_div,Rat.cast_intCast,hm,min_div_div_right hS,max_div_div_right hS,Int.cast_min,Int.cast_max] using H
  change (((mn/scale:ℤ):ℚ)/scale:ℚ) ≤ (x*y:ℝ) ∧ x*y ≤ (((-((-mx)/scale):ℤ):ℚ)/scale:ℚ)
  push_cast
  exact ⟨(quotient_lower mn).trans hr.1,hr.2.trans (by simpa only [Int.cast_neg] using quotient_upper mx)⟩

theorem abs_le_mag {X : FixedInterval} {x : ℝ} (h : X.Contains x) :
    |x| ≤ (X.mag:ℝ)/(scale:ℝ) := by
  have H := QInterval.abs_le_mag (a := X.toQ) h
  have hs : (0:ℝ)≤scale := by exact_mod_cast scale_pos.le
  simpa only [toQ,QInterval.mag,mag,Rat.cast_max,Rat.cast_neg,Rat.cast_div,Rat.cast_intCast,
    ←neg_div,max_div_div_right hs,Int.cast_max,Int.cast_neg] using H

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.FixedInterval
