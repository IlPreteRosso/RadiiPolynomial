import RadiiPolynomial.Examples.Marchal.Proof.Geometry.CenterReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreRestriction
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev Metric
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

def columnCaps (a:Array ℤ) (S:ℕ) : Prop :=
  (∑ i:Fin 70, |a[i.val]!| * ((i.val:ℤ)+1))≤2*(S:ℤ) ∧
  (∑ i:Fin 70, |a[i.val]!| * ((i.val:ℤ)+1) * (((i.val:ℤ)+1)^2-1))≤12*(S:ℤ)

instance (a:Array ℤ) (S:ℕ) : Decidable (columnCaps a S) := by unfold columnCaps;infer_instance
theorem actual_column_caps : columnCaps sineY scaleNat ∧ columnCaps sineZ scaleNat := by native_decide

theorem poly_budgets (a:Array ℤ) (S:ℕ) (h:columnCaps a S) (s:ℝ) (hs:|s|≤1) :
    |(centerPoly a).eval s|≤2*(S:ℝ) ∧ |(centerPoly a).derivative.eval s|≤4*(S:ℝ) := by
  obtain ⟨h₁,h₂⟩:=h
  have H : ∑ i:Fin 70, |((a[i.val]!:ℤ):ℝ)| * ((i.val:ℝ)+1) ≤2*(S:ℝ) := by
    have e := (Int.cast_le (R:=ℝ)).mpr h₁
    push_cast at e;exact e
  have D : ∑ i:Fin 70, |((a[i.val]!:ℤ):ℝ)| * ((i.val:ℝ)+1) * (((i.val:ℝ)+1)^2-1) ≤12*(S:ℝ) := by
    have e := (Int.cast_le (R:=ℝ)).mpr h₂
    push_cast at e;exact e
  have hm (i:Fin 70) :
      |(U ℝ i.val).eval s|≤(i.val:ℝ)+1 ∧ |(U ℝ i.val).derivative.eval s|≤((i.val:ℝ)+1)*(((i.val:ℝ)+1)^2-1)/3 := by
    have h:=(U_bounds ((i.val+1:ℕ):ℤ) s hs)
    have hlen : (((i.val+1:ℕ):ℤ).natAbs:ℝ)=(i.val:ℝ)+1 := by
      rw [Int.natAbs_natCast,Nat.cast_add_one]
    rw [hlen,show ((i.val+1:ℕ):ℤ)-1=(i.val:ℤ) by push_cast;ring] at h
    exact h
  constructor
  · simp only [centerPoly,eval_finsetSum,eval_mul,eval_C]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ H
    apply Finset.sum_le_sum;intro i _;rw [abs_mul];gcongr;exact (hm i).1
  · simp only [centerPoly,derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,eval_finsetSum,eval_mul,eval_C]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have e : ∑ i:Fin 70, |((a[i.val]!:ℤ):ℝ) * (U ℝ i.val).derivative.eval s| ≤
        (∑ i:Fin 70, |((a[i.val]!:ℤ):ℝ)| * ((i.val:ℝ)+1) * (((i.val:ℝ)+1)^2-1))/3 := by
      rw [Finset.sum_div];apply Finset.sum_le_sum;intro i _;rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (hm i).2 (abs_nonneg _)).trans_eq
      ring
    exact e.trans (by linarith only [D])

theorem nominal_norms (s:ℝ) (hs:|s|≤1) (j:Fin 10) (hj:j=4 ∨ j=5) :
    |dividedRe (timeLane regeneratedCenter j) s|≤2 ∧ |slopeRe (timeLane regeneratedCenter j) s hs|≤4 := by
  obtain ⟨e₁,e₂⟩:=center_values s hs j hj
  have h:columnCaps (sineTable j.val) scaleNat := by rcases hj with rfl|rfl;exact actual_column_caps.1;exact actual_column_caps.2
  obtain ⟨h₁,h₂⟩:=poly_budgets _ _ h s hs
  have hS:0<(scaleNat:ℝ):=by norm_num [scaleNat]
  rw [e₁,e₂,abs_div,abs_div,abs_of_pos hS]
  exact ⟨(div_le_iff₀ hS).mpr h₁,(div_le_iff₀ hS).mpr h₂⟩

theorem lane_displacement (x:ClosedState) (j:Fin 10) :
    ‖timeLane x j-timeLane regeneratedCenter j‖≤‖x-regeneratedCenter‖ := by
  change ‖partialEval 0 (x.val j)-partialEval 0 (regeneratedCenter.val j)‖≤_
  rw [←map_sub]
  apply ((partialEval 0).le_of_opNorm_le (norm_partialEval_le 0) _).trans
  simp only [one_mul]
  have h : ‖(x.val-regeneratedCenter.val) j‖≤‖x.val-regeneratedCenter.val‖ := by
    rw [sumNorm]
    exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  exact h

theorem observed_error (x:ClosedState) (hX:‖x-regeneratedCenter‖≤1/19500000)
    (j:Fin 10) (s:ℝ) (hs:|s|≤1) :
    |dividedRe (timeLane x j) s-dividedRe (timeLane regeneratedCenter j) s|≤10/19500000 ∧
    |slopeRe (timeLane x j) s hs-slopeRe (timeLane regeneratedCenter j) s hs|≤10000/19500000 := by
  let d:=timeLane x j-timeLane regeneratedCenter j
  have hd:‖d‖≤1/19500000:=(lane_displacement x j).trans hX
  have est (L:FourierL1 sourceWeight →L[ℂ] ℂ) (C:ℝ) (hC:0≤C) (hL:‖L‖≤C) :
      |(L (timeLane x j)).re-(L (timeLane regeneratedCenter j)).re|≤C/19500000 := by
    rw [←Complex.sub_re,←map_sub]
    exact (Complex.abs_re_le_norm _).trans ((L.le_opNorm d).trans ((mul_le_mul hL hd (norm_nonneg _) hC).trans_eq (by ring)))
  unfold dividedRe slopeRe
  rw [dividedValue_read _ _ hs,dividedValue_read _ _ hs]
  exact ⟨est _ 10 (by norm_num) (norm_liftCLM_le _ _ (by norm_num)),est _ 10000 (by norm_num) (norm_liftCLM_le _ _ (by norm_num))⟩

theorem product_error (y z dy dz:ℝ) (hy:|y|≤2) (hz:|z|≤4)
    (hd:|dy|≤10/19500000) (he:|dz|≤10000/19500000) :
    |(y+dy)*(z+dz)-y*z|≤1/500 := by
  rw [show (y+dy)*(z+dz)-y*z=y*dz+dy*z+dy*dz by ring]
  calc
    _ ≤ |y| *|dz|+|dy| *|z|+|dy| *|dz| := by
      simpa only [abs_mul] using (abs_add_le (y*dz+dy*z) (dy*dz)).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ 2*(10000/19500000)+10/19500000*4+10/19500000*(10000/19500000) := by gcongr
    _ ≤ _ := by norm_num

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
