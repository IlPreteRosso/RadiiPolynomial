import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointFibreShape
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreRestriction

/-! The exact dyadic axis box bounds the weighted distance between the
actual regenerated endpoint fibre and the Lagrange coefficient state. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal Complex
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def endpointAxes (j : Fin 10) (k : ℤ) (r : ℝ) : ℝ×ℝ :=
  let s : ℝ := if 0≤k then 1 else -1
  match j.val with
  | 3 => if k.natAbs=2 then (r/2,0) else (0,0)
  | 4 => if k.natAbs=2 then (0,-s*r/2) else (0,0)
  | 5 => if k.natAbs=1 then (1/2,0) else (0,0)
  | 6 => if k.natAbs=2 then (0,s*r) else (0,0)
  | 7 => if k.natAbs=2 then (r,0) else (0,0)
  | 8 => if k.natAbs=1 then (0,s/2) else (0,0)
  | 9 => if k=0 then (r^2,0) else (0,0)
  | _ => (0,0)

theorem exactEndpoint_coefficient (j : Fin 10) (k : ℤ) :
    toRealSeq (exactEndpointRows j) k =
      ⟨(endpointAxes j k triangleRadius).1,(endpointAxes j k triangleRadius).2⟩ := by
  have hC (n : ℤ) : toRealSeq (endpointCos n) k =
      (if k=n then 1/2 else 0)+(if k= -n then 1/2 else 0) := by
    simp only [endpointCos,toRealSeq_add,Pi.add_apply,toRealSeq_single]
  have hS (n : ℤ) : toRealSeq (endpointSin n) k =
      (if k=n then -I/2 else 0)+(if k= -n then I/2 else 0) := by
    simp only [endpointSin,toRealSeq_add,Pi.add_apply,toRealSeq_single]
  have hScale (r : ℂ) (f : FourierL1 sourceWeight) :
      toRealSeq (r • f) k=r*toRealSeq f k := by
    rw [toRealSeq_smul,Pi.smul_apply,smul_eq_mul]
  have hZero : toRealSeq (0:FourierL1 sourceWeight) k = 0 := by
    rw [toRealSeq_zero,Pi.zero_apply]
  fin_cases j <;> first
  | exact hZero
  | change toRealSeq ((triangleRadius:ℂ) • endpointCos 2) k=_
    rw [hScale,hC]
  | change toRealSeq ((triangleRadius:ℂ) • endpointSin 2) k=_
    rw [hScale,hS]
  | change toRealSeq (endpointCos 1) k=_
    rw [hC]
  | change toRealSeq ((-2*(triangleRadius:ℂ)) • endpointSin 2) k=_
    rw [hScale,hS]
  | change toRealSeq ((2*(triangleRadius:ℂ)) • endpointCos 2) k=_
    rw [hScale,hC]
  | change toRealSeq (-endpointSin 1) k=_
    rw [toRealSeq_neg,Pi.neg_apply,hS]
  | change toRealSeq (single 0 ((triangleRadius:ℂ)^2) : FourierL1 sourceWeight) k=_
    rw [toRealSeq_single]
  all_goals
    simp only [endpointAxes,
      show ∀ n : ℤ, n.natAbs=2 ↔ n=2 ∨ n= -2 by omega,
      show ∀ n : ℤ, n.natAbs=1 ↔ n=1 ∨ n= -1 by omega]
  all_goals try split_ifs
  all_goals try omega
  all_goals apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,pow_two]
  all_goals ring

def endpointDenom : ℝ := 2*(scaleNat:ℝ)^2

theorem endpointDenom_pos : 0<endpointDenom := by norm_num [endpointDenom,scaleNat]

theorem endpointAxes_cast (j : Fin 10) (k : ℤ) (n : ℕ) :
    let p := endpointAxes j k ((n:ℝ)/(scaleNat:ℝ))
    p.1=((endpointAtomInt j k n).1:ℝ)/endpointDenom ∧
    p.2=((endpointAtomInt j k n).2:ℝ)/endpointDenom := by
  have hS : (scaleNat:ℝ)≠0 := by norm_num [scaleNat]
  fin_cases j <;> simp [endpointAxes,endpointAtomInt,endpointDenom] <;>
    split_ifs <;> push_cast <;> constructor <;> field_simp <;> ring

theorem endpointAxis_box {a b r : ℝ} (ha : 0≤a) (h₁ : a≤r) (h₂ : r≤b)
    (j : Fin 10) (k : ℤ) :
    let x := endpointAxes j k a
    let y := endpointAxes j k b
    let z := endpointAxes j k r
    (z.1 ∈ Set.uIcc x.1 y.1) ∧ (z.2 ∈ Set.uIcc x.2 y.2) := by
  have he : r^2≤b^2 := pow_le_pow_left₀ (ha.trans h₁) h₂ _
  have hd : a^2≤r^2 := pow_le_pow_left₀ ha h₁ _
  have hSq : r^2∈Set.uIcc (a^2) (b^2) :=
    ⟨(min_le_left _ _).trans hd,he.trans (le_max_right _ _)⟩
  have hLin (c : ℝ) : c*r∈Set.uIcc (c*a) (c*b) := by
    by_cases h : 0≤c
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h₁ h),
        (mul_le_mul_of_nonneg_left h₂ h).trans (le_max_right _ _)⟩
    · have hn : c≤0 := le_of_not_ge h
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h₂ hn),
        (mul_le_mul_of_nonpos_left h₁ hn).trans (le_max_left _ _)⟩
  have half : r/2∈Set.uIcc (a/2) (b/2) := by
    convert hLin (1/2) using 2 <;> ring
  have negHalf (s : ℝ) : -s*r/2∈Set.uIcc (-s*a/2) (-s*b/2) := by
    convert hLin (-s/2) using 2 <;> ring
  have lin : r∈Set.uIcc a b := by simpa only [one_mul] using hLin 1
  fin_cases j <;> simp only [endpointAxes]
  all_goals try split_ifs
  all_goals try dsimp only
  all_goals constructor
  all_goals first | exact hSq | exact half | exact lin | exact negHalf _ | exact hLin _ | simp

private theorem realAxisBound (c : ℝ) (a b : ℤ) (z : ℝ)
    (h : z∈Set.uIcc ((a:ℝ)/endpointDenom) ((b:ℝ)/endpointDenom))
    (C : ℤ) (hc : c=(C:ℝ)/endpointDenom) :
    |c-z|≤(endpointAxisBox C a b:ℝ)/endpointDenom := by
  have hbox (a : ℤ) : |c-(a:ℝ)/endpointDenom| = ((C-a).natAbs:ℝ)/endpointDenom := by
    rw [hc,←sub_div,abs_div,abs_of_pos endpointDenom_pos,←Int.cast_sub,
      ←Int.cast_abs,←Nat.cast_natAbs]
  have h₁ : |c-(a:ℝ)/endpointDenom|≤(endpointAxisBox C a b:ℝ)/endpointDenom := by
    rw [hbox]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (C-a).natAbs (C-b).natAbs)
      endpointDenom_pos.le
  have h₂ : |c-(b:ℝ)/endpointDenom|≤(endpointAxisBox C a b:ℝ)/endpointDenom := by
    rw [hbox]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (C-a).natAbs (C-b).natAbs)
      endpointDenom_pos.le
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  let B := (endpointAxisBox C a b:ℝ)/endpointDenom
  have hmin : c-B≤z := (le_min (show c-B≤(a:ℝ)/endpointDenom by linarith [h₃.2])
    (show c-B≤(b:ℝ)/endpointDenom by linarith [h₄.2])).trans h.1
  have hmax : z≤c+B := h.2.trans (max_le (show (a:ℝ)/endpointDenom≤c+B by linarith [h₃.1])
    (show (b:ℝ)/endpointDenom≤c+B by linarith [h₄.1]))
  change |c-z|≤B
  apply abs_le.mpr
  exact ⟨by linarith only [hmax],by linarith only [hmin]⟩

theorem endpoint_mode_bound (j : Fin 10) (k : ℤ) (hk : k.natAbs≤70) :
    ‖toRealSeq (partialEval Real.pi (regenerated j)-exactEndpointRows j) k‖ ≤
      (endpointModeBox j k:ℝ)/endpointDenom := by
  let z := toRealSeq (partialEval Real.pi (regenerated j)) k
  let v := toRealSeq (exactEndpointRows j) k
  let c := endpointCenterInt j k
  let a := endpointAtomInt j k endpointRadiusLo
  let b := endpointAtomInt j k endpointRadiusHi
  have hz : z=gauss c.1 c.2/(scaleNat:ℂ) := evaluatedCenter_endpoint_coeff j k hk
  have hv : v=(⟨(endpointAxes j k triangleRadius).1,(endpointAxes j k triangleRadius).2⟩:ℂ) :=
    exactEndpoint_coefficient j k
  have hS : (scaleNat:ℝ)≠0 := by norm_num [scaleNat]
  have hPair : z.re=((2*(scaleNat:ℤ)*c.1:ℤ):ℝ)/endpointDenom ∧
      z.im=((2*(scaleNat:ℤ)*c.2:ℤ):ℝ)/endpointDenom := by
    rw [hz]
    have hcast : (scaleNat:ℂ)=((scaleNat:ℝ):ℂ) := by simp
    rw [hcast,div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.mul_im]
    simp [gauss,endpointDenom]
    constructor <;> field_simp
  have hEnds := endpointAxes_cast j k endpointRadiusLo
  have hEnds' := endpointAxes_cast j k endpointRadiusHi
  have hR := endpointAxis_box (by positivity) triangleRadius_bracket.1 triangleRadius_bracket.2 j k
  have hr : v.re∈Set.uIcc ((a.1:ℝ)/endpointDenom) ((b.1:ℝ)/endpointDenom) := by
    rw [hv,←hEnds.1,←hEnds'.1]
    exact hR.1
  have hi : v.im∈Set.uIcc ((a.2:ℝ)/endpointDenom) ((b.2:ℝ)/endpointDenom) := by
    rw [hv,←hEnds.2,←hEnds'.2]
    exact hR.2
  rw [toRealSeq_sub,Pi.sub_apply]
  change ‖z-v‖≤_
  refine (Complex.norm_le_abs_re_add_abs_im (z-v)).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  refine (add_le_add (realAxisBound _ _ _ _ hr _ hPair.1)
    (realAxisBound _ _ _ _ hi _ hPair.2)).trans_eq ?_
  unfold endpointModeBox
  push_cast
  rw [add_div]

theorem endpoint_fibre_distance :
    ‖fibrePoint Real.pi regeneratedCenter.val-exactEndpointFibre‖ < (5/10^16:ℝ) := by
  let D := endpointDenom*10^70
  have hD : 0<D := mul_pos endpointDenom_pos (by positivity)
  have hScalar : (10^16:ℝ)*(endpointBoxNumerator:ℝ)<5*D := by
    unfold D endpointDenom
    exact_mod_cast endpointBox_check
  have hSum : ‖fibrePoint Real.pi regeneratedCenter.val-exactEndpointFibre‖ ≤
      (endpointBoxNumerator:ℝ)/D := by
    rw [sumNorm]
    unfold endpointBoxNumerator
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    let f : FourierL1 sourceWeight := partialEval Real.pi (regenerated j)-exactEndpointRows j
    change ‖f‖ ≤ _
    rw [norm_eq_tsum,Nat.cast_sum,Finset.sum_div]
    rw [tsum_eq_sum (s := Finset.Icc (-70:ℤ) 70)]
    · apply Finset.sum_le_sum
      intro k hk
      have hK : k.natAbs≤70 := by have := Finset.mem_Icc.mp hk; omega
      rw [norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight]
      change ‖toRealSeq f k‖*(11/10:ℝ)^k.natAbs ≤ _
      refine (mul_le_mul_of_nonneg_right (endpoint_mode_bound j k hK) (by positivity)).trans_eq ?_
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow]
      have hPow : (10:ℝ)^k.natAbs*10^(70-k.natAbs)=10^70 := by
        rw [←pow_add,Nat.add_sub_of_le hK]
      have hD0 : endpointDenom≠0 := endpointDenom_pos.ne'
      dsimp [D]
      field_simp
      nlinarith only [hPow]
    · intro k hk
      have hK : ¬k.natAbs≤70 := by
        intro h
        apply hk
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      rw [norm_eq_abs_toReal_mul_weight]
      have hr : toRealSeq f k=0 := by
        unfold f
        rw [toRealSeq_sub,Pi.sub_apply,partialEval_regenerated_coeff,ite_eq_right hK,
          exactEndpoint_coefficient]
        have h0 : k≠0 := by omega
        have h1 : k.natAbs≠1 := by omega
        have h2 : k.natAbs≠2 := by omega
        fin_cases j <;> simp [endpointAxes,h0,h1,h2] <;> rfl
      rw [hr,norm_zero,zero_mul]
  refine hSum.trans_lt ((div_lt_iff₀ hD).mpr ?_)
  linarith only [hScalar]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
