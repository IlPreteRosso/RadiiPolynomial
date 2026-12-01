import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridModel

/-! The exact integer square-root budgets give the required lower
bound at every rational parameter node. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1050000

def distanceNodeDenom : ℝ := (scaleNat:ℝ)*8^20
def distanceTimeModes : Finset (Fin 71) := Finset.univ.filter (fun k => k.val≠0)

def distanceLower (s : ℝ) : ℝ :=
  (distancePoly 0 s).re - 2*∑ k ∈ distanceTimeModes, ‖distancePoly k s‖

theorem distanceNodeDenom_pos : 0<distanceNodeDenom := by
  norm_num [distanceNodeDenom,scaleNat]

private theorem gaussNormUpper_sq (p : ℤ×ℤ) :
    p.1.natAbs^2+p.2.natAbs^2 ≤ (gaussNormUpper p)^2 := by
  unfold gaussNormUpper
  dsimp only
  split_ifs with h
  · exact h.ge
  · exact (Nat.lt_succ_sqrt' _).le

theorem norm_gauss_le_upper (p : ℤ×ℤ) : ‖gaussianValue p‖ ≤ (gaussNormUpper p:ℝ) := by
  have hq : (p.1.natAbs:ℝ)^2+(p.2.natAbs:ℝ)^2 ≤ (gaussNormUpper p:ℝ)^2 := by
    exact_mod_cast gaussNormUpper_sq p
  have ha : (p.1.natAbs:ℝ)=|(p.1:ℝ)| := by rw [←Int.cast_abs,←Nat.cast_natAbs]
  have hb : (p.2.natAbs:ℝ)=|(p.2:ℝ)| := by rw [←Int.cast_abs,←Nat.cast_natAbs]
  rw [ha,hb,sq_abs,sq_abs] at hq
  have hh : ‖gaussianValue p‖^2=(p.1:ℝ)^2+(p.2:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [gaussianValue,gauss,pow_two]
  rw [←hh] at hq
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp hq

private theorem costFold (l : List (Fin 71)) (f : Fin 71→ℕ) (n : ℕ) :
    l.foldl (fun b k => b+f k) n=n+(l.map f).sum := by
  induction l generalizing n with
  | nil => simp
  | cons k l ih => simp [ih,add_assoc]

theorem distanceGridLower_sum (j : ℤ) :
    distanceGridLower distanceMonomials j =
      (distanceGridValue distanceMonomials j 0).1-
        2*((∑ k ∈ distanceTimeModes, gaussNormUpper
          (distanceGridValue distanceMonomials j k)):ℕ) := by
  unfold distanceGridLower distanceTimeModes
  dsimp only
  rw [costFold,zero_add]
  rw [←List.sum_toFinset _ ((List.nodup_finRange 71).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  simp only [decide_eq_true_eq]

private theorem distancePoly_node_re (j : ℤ) :
    (distancePoly 0 ((j:ℝ)/8)).re =
      ((distanceGridValue distanceMonomials j 0).1:ℝ)/distanceNodeDenom := by
  rw [distancePoly_node]
  have hD : ((scaleNat:ℂ)*8^20)=(distanceNodeDenom:ℂ) := by
    simp [distanceNodeDenom]
  rw [hD,div_eq_mul_inv,←Complex.ofReal_inv]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hr : (gaussianValue (distanceGridValue distanceMonomials j 0)).re =
      ((distanceGridValue distanceMonomials j 0).1:ℝ) := by simp [gaussianValue,gauss]
  rw [hr,div_eq_mul_inv]

private theorem distancePoly_node_norm (j : ℤ) (k : Fin 71) :
    ‖distancePoly k ((j:ℝ)/8)‖ ≤
      (gaussNormUpper (distanceGridValue distanceMonomials j k):ℝ)/distanceNodeDenom := by
  rw [distancePoly_node]
  have hD : ((scaleNat:ℂ)*8^20)=(distanceNodeDenom:ℂ) := by
    simp [distanceNodeDenom]
  rw [hD,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos distanceNodeDenom_pos]
  exact div_le_div_of_nonneg_right (norm_gauss_le_upper _) distanceNodeDenom_pos.le

theorem distanceLower_grid (j : ℤ) (h₁ : -8 ≤ j) (h₂ : j ≤ 8) :
    (269/1000:ℝ)<distanceLower ((j:ℝ)/8) := by
  let i : Fin 17 := ⟨(j+8).toNat,by omega⟩
  have hi : (i.val:ℤ)-8=j := by dsimp [i]; omega
  have h := distance_nodes_check i
  rw [hi,distanceGridLower_sum] at h
  let a : ℤ := (distanceGridValue distanceMonomials j 0).1
  let b : ℕ := ∑ k ∈ distanceTimeModes, gaussNormUpper (distanceGridValue distanceMonomials j k)
  have hCast : (269:ℝ)*distanceNodeDenom<1000*((a:ℝ)-2*(b:ℝ)) := by
    unfold distanceNodeDenom
    exact_mod_cast h
  have hz : (269/1000:ℝ)<((a:ℝ)-2*(b:ℝ))/distanceNodeDenom := by
    apply (lt_div_iff₀ distanceNodeDenom_pos).mpr
    linarith
  refine hz.trans_le ?_
  unfold distanceLower
  rw [distancePoly_node_re]
  have hsum : (∑ k ∈ distanceTimeModes, ‖distancePoly k ((j:ℝ)/8)‖) ≤ (b:ℝ)/distanceNodeDenom := by
    unfold b
    rw [Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => distancePoly_node_norm j k
  have he :
      ((a:ℝ)-2*(b:ℝ))/distanceNodeDenom=(a:ℝ)/distanceNodeDenom-2*((b:ℝ)/distanceNodeDenom) := by
    ring
  rw [he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) _

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
