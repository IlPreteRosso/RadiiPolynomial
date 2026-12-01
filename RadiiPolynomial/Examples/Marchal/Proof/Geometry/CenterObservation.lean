import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.DividedReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridModel
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩
def posMode (i:Fin 70) : ℤ := i.val+1
private theorem gaussAdd_read (z:ℤ×ℤ) : gaussAdd z=gauss z.1 z.2 := rfl
def coeffAtZero (j:Fin 10) (k:ℤ) : ℂ := gaussAdd (rawAtZero j.val k)/(scaleNat:ℂ)
theorem center_coeff_zero (j:Fin 10) (k:ℤ) (hk:k.natAbs≤70) :
    toRealSeq (partialEval 0 (regenerated j)) k=coeffAtZero j k := by
  rw [partialEval_regenerated_coeff,ite_eq_left hk,coeffAtZero,rawAtZero,map_sum,Finset.sum_div,
    ←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro n _
  simp [phase,nominal,gaussAdd_read,div_eq_inv_mul]

def pairCenter (j:Fin 10) : FourierL1 sourceWeight :=
  ∑ i:Fin 70, (single (posMode i) (coeffAtZero j (posMode i)) +
    single (-(posMode i)) (coeffAtZero j (-(posMode i))))

theorem posMode_inj : Function.Injective posMode := by intro i j he;apply Fin.ext;unfold posMode at he;omega
theorem center_zero_mode (j:Fin 10) (hj:j=4 ∨ j=5) : rawAtZero j.val 0=0 := by
  rcases hj with rfl|rfl <;> native_decide

theorem pairCenter_eq (j:Fin 10) (hj:j=4 ∨ j=5) : pairCenter j=partialEval 0 (regenerated j) := by
  apply ext_toRealSeq;funext k
  simp only [pairCenter,toRealSeq_finset_sum,toRealSeq_add,Pi.add_apply,toRealSeq_single]
  by_cases hk:k.natAbs≤70
  · rw [center_coeff_zero _ _ hk]
    rcases lt_trichotomy k 0 with hn|rfl|hp
    · let i:Fin 70:=⟨(-k-1).toNat,by omega⟩
      have he:k= -posMode i := by change k= -(((-k-1).toNat:ℤ)+1);omega
      have hp (a:Fin 70) : k≠posMode a := by unfold posMode;omega
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_right (hp i),ite_eq_left he,zero_add,he]
      · intro a _ hne
        have hn': k≠ -posMode a := fun e=>hne (posMode_inj (neg_inj.mp (e.symm.trans he)))
        simp only [ite_eq_right (hp a),ite_eq_right hn',add_zero]
      · simp
    · have hp (a:Fin 70) : (0:ℤ)≠posMode a := by unfold posMode;omega
      have hn (a:Fin 70) : (0:ℤ)≠ -posMode a := by unfold posMode;omega
      rw [show coeffAtZero j 0=0 by simp [coeffAtZero,center_zero_mode j hj]]
      apply Finset.sum_eq_zero;intro a _;rw [ite_eq_right (hp a),ite_eq_right (hn a),add_zero]
    · let i:Fin 70:=⟨(k-1).toNat,by omega⟩
      have he:k=posMode i := by change k=((k-1).toNat:ℤ)+1;omega
      have hn (a:Fin 70) : k≠ -posMode a := by unfold posMode;omega
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left he,ite_eq_right (hn i),add_zero,he]
      · intro a _ hne
        have hne':k≠posMode a:=fun e=>hne (posMode_inj (e.symm.trans he))
        rw [ite_eq_right hne',ite_eq_right (hn a),add_zero]
      · simp
  · rw [partialEval_regenerated_coeff,ite_eq_right hk]
    apply Finset.sum_eq_zero;intro i _
    have hp:k≠posMode i := by unfold posMode;have:=i.isLt;omega
    have hn:k≠ -posMode i := by unfold posMode;have:=i.isLt;omega
    simp [hp,hn]

def rotQuarter (k:ℤ) (z:ℤ×ℤ) : ℤ×ℤ :=
  match k%4 with | 0 => (z.2,-z.1) | 1 => z | 2 => (-z.2,z.1) | _ => (-z.1,-z.2)

theorem quarter_gauss (k:ℤ) (z:ℤ×ℤ) : quarter k*gaussAdd z=gaussAdd (rotQuarter k z) := by
  have h4 : phase (Real.pi/2) (4*(k/4))=1 := by
    unfold phase
    rw [show ((4*(k/4):ℤ):ℂ)*(Real.pi/2:ℝ)*Complex.I=
      ((k/4:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast;ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hk : k=4*(k/4)+k%4 := by omega
  have hi : phase (Real.pi/2) 1=Complex.I := by
    simp only [phase,Int.cast_one,one_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : phase (Real.pi/2) 2=Complex.I^2 := by
    rw [show (2:ℤ)=1+1 by decide,phase_additive_modes,hi,pow_two]
  have h3 : phase (Real.pi/2) 3=Complex.I^3 := by
    rw [show (3:ℤ)=2+1 by decide,phase_additive_modes,h2,hi];ring
  have hres : phase (Real.pi/2) k=phase (Real.pi/2) (k%4) := by
    conv_lhs => rw [hk,phase_additive_modes,h4,one_mul]
  rcases z with ⟨a,b⟩
  have cases4 : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  unfold quarter
  rw [hres]
  have h0:phase (Real.pi/2) 0=1 := by simp [phase]
  rcases cases4 with h|h|h|h <;> rw [h] <;> simp only [rotQuarter,h,h0,hi,h2,h3,gaussAdd_read] <;>
    apply Complex.ext <;> norm_num [gauss,Complex.mul_re,Complex.mul_im,pow_succ]

theorem signed_pair_check (j:Fin 10) (hj:j=4 ∨ j=5) : ∀ i:Fin 70,
  rotQuarter (posMode i) (rawAtZero j.val (posMode i))-
    rotQuarter (-(posMode i)) (rawAtZero j.val (-(posMode i)))=((sineTable j.val)[i.val]!,0) := by
  rcases hj with rfl|rfl <;> native_decide

theorem pair_factor (j:Fin 10) (hj:j=4 ∨ j=5) (i:Fin 70) :
    coeffAtZero j (posMode i)*quarter (posMode i) -
      coeffAtZero j (-(posMode i))*quarter (-(posMode i)) =
      (((sineTable j.val)[i.val]!:ℤ):ℂ)/(scaleNat:ℂ) := by
  have he:=congrArg gaussAdd (signed_pair_check j hj i)
  rw [map_sub,←quarter_gauss,←quarter_gauss] at he
  have hh (u:ℤ) : gaussAdd (u,0)=(u:ℂ) := by rw [gaussAdd_read];simp [gauss]
  rw [hh] at he
  unfold coeffAtZero
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,mul_comm _ (quarter _),mul_comm _ (quarter _)]
  exact congrArg (fun c:ℂ => c/(scaleNat:ℂ)) he

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
