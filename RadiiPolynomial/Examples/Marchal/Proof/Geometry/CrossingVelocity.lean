import RadiiPolynomial.Examples.Marchal.Proof.Geometry.CenterObservation
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.AngularIdentity
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreRestriction
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩
def timeIndex (i:Fin 141):ℤ:=i.val-70
theorem timeIndex_inj : Function.Injective timeIndex := by
  intro i j he;apply Fin.ext;unfold timeIndex at he;omega
def centerTime (j:Fin 10) : FourierL1 sourceWeight := ∑ i:Fin 141,single (timeIndex i) (coeffAtZero j (timeIndex i))
theorem centerTime_eq (j:Fin 10) : centerTime j=timeLane regeneratedCenter j := by
  apply ext_toRealSeq;funext k
  simp only [centerTime,toRealSeq_finset_sum,toRealSeq_single]
  change _=toRealSeq (partialEval 0 (regenerated j)) k
  by_cases h:k.natAbs≤70
  · rw [center_coeff_zero _ _ h]
    let i:Fin 141:=⟨(k+70).toNat,by omega⟩
    have e:k=timeIndex i := by change k=((k+70).toNat:ℤ)-70;omega
    rw [e];simp only [timeIndex_inj.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · rw [partialEval_regenerated_coeff,ite_eq_right h]
    apply Finset.sum_eq_zero; intro i _
    apply ite_eq_right;unfold timeIndex;have:=i.isLt;omega

def crossingSum (j:ℕ) : ℤ := ∑ i:Fin 141, -(rotQuarter (timeIndex i) (rawAtZero j (timeIndex i))).2

theorem crossing_check : 5*crossingSum 7< -(4*(scaleNat:ℤ)) ∧ 5*crossingSum 8< -(4*(scaleNat:ℤ)) := by native_decide

theorem crossing_read (j:Fin 10) :
    readReal regeneratedCenter 0 j (Real.pi/2) = (crossingSum j.val:ℝ)/(scaleNat:ℝ) := by
  change (trajectory (fun i=>regeneratedCenter.val i) 0 j (Real.pi/2)).re=_
  rw [←lane_time,←centerTime_eq,centerTime,map_sum,←Complex.reCLM_apply,map_sum,crossingSum,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i _
  rw [Complex.reCLM_apply,single_smul,map_smul,smul_eq_mul,eval_time_atom,coeffAtZero]
  let n:=timeIndex i
  let u:=rawAtZero j.val n
  have e:phase (Real.pi/2) n=Complex.I*quarter n := by unfold quarter;ring_nf;simp [Complex.I_sq]
  change ((gaussAdd u/(scaleNat:ℂ))*phase (Real.pi/2) n).re=((-(rotQuarter n u).2:ℤ):ℝ)/scaleNat
  rw [e,show (gaussAdd u/(scaleNat:ℂ))*(Complex.I*quarter n)=
      (Complex.I*(quarter n*gaussAdd u))/(scaleNat:ℂ) by ring,quarter_gauss]
  change (Complex.I*gauss (rotQuarter n u).1 (rotQuarter n u).2/(scaleNat:ℂ)).re=_
  simp [gauss,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.normSq_natCast]
  field_simp

theorem root_crossing_speeds (x:ClosedState) (hX:‖x-regeneratedCenter‖≤1/19500000) :
    readV x 0 1 (Real.pi/2)< -3/4 ∧ readV x 0 2 (Real.pi/2)< -3/4 := by
  have err (j:Fin 10) : |readReal x 0 j (Real.pi/2)-readReal regeneratedCenter 0 j (Real.pi/2)|≤1/19500000 := by
    change |(trajectory (fun i=>x.val i) 0 j _).re-(trajectory (fun i=>regeneratedCenter.val i) 0 j _).re|≤_
    rw [←lane_time,←lane_time,←Complex.sub_re,←map_sub]
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_scalarTimeEval_le _ _).trans
    change ‖partialEval 0 (x.val j)-partialEval 0 (regeneratedCenter.val j)‖≤_
    rw [←map_sub];apply ((partialEval 0).le_of_opNorm_le (norm_partialEval_le 0) _).trans
    rw [one_mul]
    apply le_trans _ hX
    change ‖(x.val-regeneratedCenter.val) j‖≤‖x.val-regeneratedCenter.val‖
    rw [sumNorm];exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  have estimate (j:Fin 10) (hb:5*crossingSum j.val< -(4*(scaleNat:ℤ))) :
      readReal x 0 j (Real.pi/2)< -3/4 := by
    have h:5*(crossingSum j.val:ℝ)< -(4*(scaleNat:ℝ)):=by exact_mod_cast hb
    have hS:0<(scaleNat:ℝ):=by norm_num [scaleNat]
    have hx:= (abs_le.mp (err j)).2
    rw [crossing_read] at hx
    have hf : (crossingSum j.val:ℝ)/(scaleNat:ℝ) < -4/5 := (div_lt_iff₀ hS).2 (by linarith only [h])
    linarith only [hx,hf]
  exact ⟨estimate 7 crossing_check.1,estimate 8 crossing_check.2⟩
end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
