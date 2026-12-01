import RadiiPolynomial.Examples.Marchal.Proof.Derivative.AmplitudeNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceCentrePoly
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.LiftedTrajectory

/-! The exact rational polynomial in the sign check is the actual
realized amplitude row of the regenerated centre. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def amplitudePoly : ℝ[X] := amplitudePolyQ.map (Rat.castHom ℝ)

theorem amplitude_real_eval (θ : ℝ) :
    (scalarRealization θ 0 (regenerated 0)).re=amplitudePoly.eval (Real.cos θ) := by
  let u := partialEval θ (regenerated 0)
  have hT (k : ℤ) (hk : k≠0) : toRealSeq u k=0 := by
    have hM := ((mem_iff_marks _).mp regeneratedCenter.property).2.2 0
    change toRealSeq (partialEval θ (regenerated 0)) k=0
    rw [partialEval_coefficient]
    have hSel : selectTime k (regenerated 0)=0 := by
      apply ext_toRealSeq
      funext n
      rw [selectTime_coeff,toRealSeq_zero,Pi.zero_apply]
      apply hM k n
      simpa [allowedMode] using hk
    rw [hSel,map_zero]
  have hObs : scalarRealization θ 0 (regenerated 0)=toRealSeq u 0 := by
    rw [scalarRealization_readback]
    change Fourier.realization (toRealSeq u) 0=_
    unfold Fourier.realization
    rw [tsum_eq_single 0 fun k hk => by simp [hT k hk]]
    simp
  have hEven (n : ℤ) (h : n.natAbs≤20) :
      nominal (0:Fin 10) (0,-n)=nominal 0 (0,n) := by
    have hI : indexed 70 20 (0,n) :=
      (indexed_iff_abs _ _ _).mpr ⟨by norm_num,h⟩
    have he := (coeff_data_symmetry 0 hI).1
    change center 0 0 (-n)=center 0 0 n at he
    unfold nominal
    rw [show (0:Fin 10).val=0 from rfl,he]
  have hQ : toRealSeq u 0=
      ∑ m : Fin 21, ((amplitudeMonomialInt m:ℂ)/(scaleNat:ℂ)*
        (Real.cos θ:ℂ)^m.val) := by
    change toRealSeq (partialEval θ (regenerated 0)) 0 = _
    rw [partialEval_coefficient,selectTime_regenerated _ _ (by decide),
      parameterValue_even_cheb_fin θ 20 _ hEven]
    simp only [eval_T_monomials,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    unfold amplitudeMonomialInt
    rw [Int.cast_sum,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    have hReal : (center 0 0 n.val).2=0 := by
      let i : Fin 41 := ⟨20+n.val,by omega⟩
      have hN := center_conjugate_check (0:Fin 10) (70:Fin 141) i
      have hIdx : (i.val:ℤ)-20=(n.val:ℤ) := by dsimp [i]; omega
      have hs := congrArg Prod.snd hN
      change (center 0 0 ((i.val:ℤ)-20)).2=-(center 0 0 ((i.val:ℤ)-20)).2 at hs
      rw [hIdx] at hs
      omega
    unfold nominal gauss
    simp only [show (0:Fin 10).val=0 from rfl,hReal,Int.cast_zero,mul_zero,add_zero]
    split_ifs <;> push_cast <;> ring
  rw [hObs,hQ]
  unfold amplitudePoly amplitudePolyQ
  rw [Polynomial.map_sum,eval_finsetSum]
  rw [←Complex.reCLM_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Complex.reCLM_apply,←Complex.ofReal_intCast,←Complex.ofReal_natCast,
    ←Complex.ofReal_div,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_X,
    eval_mul,eval_C,eval_pow,eval_X]
  have he : (Rat.castHom ℝ) ((amplitudeMonomialInt m:ℚ)/(scaleNat:ℚ)) =
      (amplitudeMonomialInt m:ℝ)/(scaleNat:ℝ) :=
    (map_div₀ (Rat.castHom ℝ) _ _).trans (by
      simp only [_root_.map_intCast,_root_.map_natCast])
  rw [he]

theorem amplitude_centre_divided_lower (s : ℝ)
    (hs : s∈Set.Icc (-1:ℝ) 1) :
    amplitudePoly.eval s-amplitudePoly.eval (-1)≥(579/1000:ℝ)*(s+1) := by
  let t := (s+1)/2
  have ht : 0≤t ∧ t≤1 := ⟨by unfold t; linarith [hs.1],by unfold t; linarith [hs.2]⟩
  let B (i : Fin 20) := (bernsteinPolynomial ℝ 19 i.val).eval t
  have hB (i : Fin 20) : 0≤B i := by
    unfold B bernsteinPolynomial
    simp only [eval_mul,eval_natCast,eval_pow,eval_X,eval_sub,eval_one]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _))
      (pow_nonneg (sub_nonneg.mpr ht.2) _)
  have hS : (∑ i : Fin 20, B i)=1 := by
    have h := congrArg (Polynomial.eval t) (bernsteinPolynomial.sum ℝ 19)
    rw [eval_finsetSum,eval_one,←Fin.sum_univ_eq_sum_range (fun n => (bernsteinPolynomial ℝ 19 n).eval t)] at h
    exact h
  have hBt : (579/1000:ℝ) ≤ ((amplitudeBernsteinQ.map (Rat.castHom ℝ)).eval t) := by
    have hi (i : Fin 20) : (579/1000:ℝ)≤(amplitudeBernsteinCoeff i:ℝ) := by
      have hh : ((579/1000:ℚ):ℝ) ≤ (amplitudeBernsteinCoeff i:ℝ) :=
        Rat.cast_le.mpr (amplitudeBernstein_positive_check i).le
      simpa only [Rat.cast_div,Rat.cast_ofNat] using hh
    unfold amplitudeBernsteinQ
    rw [Polynomial.map_sum,eval_finsetSum]
    calc
      _ = ∑ i : Fin 20, (579/1000:ℝ)*B i := by rw [←Finset.mul_sum,hS,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,bernsteinPolynomial.map]
        exact mul_le_mul_of_nonneg_right (hi i) (hB i)
  have h := congrArg (fun p : ℚ[X] => (p.map (Rat.castHom ℝ)).eval t)
    amplitudeBernstein_identity_check
  have hsEq : 2*t-1=s := by unfold t; ring
  have hNeg : (Rat.castHom ℝ) (amplitudePolyQ.eval (-1:ℚ))=amplitudePoly.eval (-1) := by
    unfold amplitudePoly
    rw [eval_map]
    symm
    simpa only [map_neg,map_one] using
      (eval₂_at_apply (p := amplitudePolyQ) (Rat.castHom ℝ) (-1))
  simp only [Polynomial.map_sub,Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_one,Polynomial.map_ofNat,map_X,eval_sub,eval_mul,eval_X,
    eval_one,eval_comp,eval_C,eval_ofNat,hsEq,hNeg] at h
  have hReal :
      amplitudePoly.eval s-amplitudePoly.eval (-1)=
        (2*t)*((amplitudeBernsteinQ.map (Rat.castHom ℝ)).eval t) := h
  rw [hReal,show s+1=2*t by unfold t; ring]
  rw [mul_comm (579/1000:ℝ)]
  exact mul_le_mul_of_nonneg_left hBt (mul_nonneg (by norm_num) ht.1)

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
