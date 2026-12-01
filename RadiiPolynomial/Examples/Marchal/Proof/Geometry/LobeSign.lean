import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeStability
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev Metric
noncomputable section

theorem vertical_constant_dominates :
    5*(sineZ[0]!-∑ i:Fin 69, |sineZ[i.val+1]!| *((i.val:ℤ)+2))≥4*(scaleNat:ℤ) := by native_decide

private theorem lower_envelope (a b c v:ℝ) (A:4*a≤5*(b-c)) (B:-c≤v) : 4*a/5≤b+v := by linarith
private theorem value_lower (a:Array ℤ) (S:ℕ)
    (bound:4*(S:ℤ)≤5*(a[0]!-∑ i:Fin 69, |a[i.val+1]!| *((i.val:ℤ)+2))) (s:ℝ) (hs:|s|≤1) :
    4*(S:ℝ)/5≤(centerPoly a).eval s := by
  have hb:4*(S:ℝ)≤5*(((a[0]!:ℤ):ℝ)-∑ i:Fin 69, |((a[i.val+1]!:ℤ):ℝ)| *((i.val:ℝ)+2)) := by exact_mod_cast bound
  have hu (i:Fin 69) : |(U ℝ (i.val+1)).eval s|≤(i.val:ℝ)+2 := by
    have h:=(U_bounds ((i.val+2:ℕ):ℤ) s hs).1
    have hlen : (((i.val+2:ℕ):ℤ).natAbs:ℝ)=(i.val:ℝ)+2 := by
      rw [Int.natAbs_natCast];push_cast;rfl
    rw [hlen,show ((i.val+2:ℕ):ℤ)-1=(i.val:ℤ)+1 by push_cast;ring] at h
    exact h
  have hmin : -(∑ i:Fin 69, |((a[i.val+1]!:ℤ):ℝ)| *((i.val:ℝ)+2)) ≤
      ∑ i:Fin 69, ((a[i.val+1]!:ℤ):ℝ)*(U ℝ (i.val+1)).eval s := by
    rw [←Finset.sum_neg_distrib];apply Finset.sum_le_sum;intro i _
    apply (neg_le_neg (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))).trans
    rw [←abs_mul];exact neg_abs_le _
  rw [centerPoly,eval_finsetSum,Fin.sum_univ_succ]
  simp only [eval_mul,eval_C,Fin.val_zero,Nat.cast_zero,U_zero,mul_one,Fin.val_succ,Nat.cast_add_one]
  exact lower_envelope _ _ _ _ hb hmin

theorem divided_vertical_positive (x:ClosedState) (hx:‖x-regeneratedCenter‖≤1/19500000) (s:ℝ) (hs:|s|≤1) :
    3/4<dividedRe (timeLane x 5) s := by
  have he:=(center_values s hs 5 (Or.inr rfl)).1
  have hl:=value_lower sineZ scaleNat vertical_constant_dominates s hs
  have hS:0<(scaleNat:ℝ):=by norm_num [scaleNat]
  have hnom : (4/5:ℝ)≤dividedRe (timeLane regeneratedCenter 5) s := by
    rw [he,le_div_iff₀ hS]
    exact (show 4/5*(scaleNat:ℝ)=4*(scaleNat:ℝ)/5 by ring).trans_le hl
  have hd:=(abs_le.mp (observed_error x hx 5 s hs).1).1
  linarith only [hnom,hd]

theorem first_lobe_z_pos (x:ClosedState) (hx:‖x-regeneratedCenter‖≤1/19500000) (t:ℝ) (ht:t∈Set.Ioo (-(Real.pi/2)) (Real.pi/2)) :
    0<readU x 0 2 t := by
  change 0<readReal x 0 5 t
  rw [read_divided x 5 (Or.inr rfl) t]
  exact mul_pos (Real.cos_pos_of_mem_Ioo ht) (lt_trans (by norm_num) (divided_vertical_positive x hx _ (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)))

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
