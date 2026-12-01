import RadiiPolynomial.Examples.Marchal.Proof.Lagrange.FibreData
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FamilyRealization
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CenterFibreReadback
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointNumbers
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DistanceGridModel

/-! The exact coefficient state of the Lagrange fibre, in the
normalization and bilateral time weights of the validated family. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

theorem triangleRadius_pos : 0<triangleRadius := by
  unfold triangleRadius
  positivity

theorem triangleRadius_six : 3*triangleRadius^6=1 := by
  have h3 : (0:ℝ)<3 := by norm_num
  unfold triangleRadius
  rw [←Real.rpow_natCast,←Real.rpow_mul h3.le]
  norm_num

theorem triangleRadius_bracket :
    (endpointRadiusLo:ℝ)/(scaleNat:ℝ) ≤ triangleRadius ∧
      triangleRadius ≤ (endpointRadiusHi:ℝ)/(scaleNat:ℝ) := by
  have hS : 0<(scaleNat:ℝ) := by norm_num [scaleNat]
  have hLo : (3:ℝ)*(endpointRadiusLo:ℝ)^6 ≤ (scaleNat:ℝ)^6 := by
    exact_mod_cast endpointRadiusLo_check
  have hHi : (scaleNat:ℝ)^6 < (3:ℝ)*(endpointRadiusHi:ℝ)^6 := by
    exact_mod_cast endpointRadiusHi_check
  have hSL : (0:ℝ)<(scaleNat:ℝ)^6 := by positivity
  have hpow (n : ℕ) : 3*((n:ℝ)/(scaleNat:ℝ))^6=3*(n:ℝ)^6/(scaleNat:ℝ)^6 := by
    rw [div_pow,mul_div_assoc]
  have hr := triangleRadius_six
  constructor
  · refine (pow_le_pow_iff_left₀ (by positivity) triangleRadius_pos.le (by decide : 6≠0)).mp ?_
    have h : 3*((endpointRadiusLo:ℝ)/(scaleNat:ℝ))^6≤1 := by
      rw [hpow,div_le_iff₀ hSL,one_mul]
      exact hLo
    linarith only [h,hr]
  · refine (pow_le_pow_iff_left₀ triangleRadius_pos.le (by positivity) (by decide : 6≠0)).mp ?_
    have h : 1≤3*((endpointRadiusHi:ℝ)/(scaleNat:ℝ))^6 := by
      rw [hpow,le_div_iff₀ hSL,one_mul]
      exact hHi.le
    linarith only [h,hr]

theorem phase_pi_sign (n : ℤ) : phase Real.pi n=if n%2=0 then 1 else -1 := by
  have hZ : phase Real.pi (2*(n/2))=1 := by
    unfold phase
    rw [show ((2*(n/2):ℤ):ℂ)*(Real.pi:ℂ)*I=
      ((n/2:ℤ):ℂ)*(2*(Real.pi:ℂ)*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hn : n = 2*(n/2)+n%2 := by omega
  conv_lhs => rw [hn,phase_additive_modes,hZ,one_mul]
  rcases Int.emod_two_eq_zero_or_one n with h|h
  · simp [h,phase]
  · simp [h,phase,Complex.exp_pi_mul_I]

theorem endpointCenterInt_sum (j : Fin 10) (k : ℤ) :
    endpointCenterInt j k=∑ n : Fin 41,
      let c := center j.val k ((n.val:ℤ)-20)
      let e : ℤ := if n.val%2=0 then 1 else -1
      (e*c.1,e*c.2) := by
  have fold (l : List (Fin 41)) (f : Fin 41→ℤ×ℤ) (u : ℤ×ℤ) :
      l.foldl (fun a n => a+f n) u=u+(l.map f).sum := by
    induction l generalizing u with
    | nil => simp
    | cons n rest ih => simp [ih,add_assoc]
  unfold endpointCenterInt
  let f (n : Fin 41) :=
    let c := center j.val k ((n.val:ℤ)-20)
    let e : ℤ := if n.val%2=0 then 1 else -1
    (e*c.1,e*c.2)
  change (List.finRange 41).foldl (fun a n => a+f n) 0=_
  rw [fold,zero_add,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem evaluatedCenter_endpoint_coeff (j : Fin 10) (k : ℤ) (hk : k.natAbs≤70) :
    toRealSeq (partialEval Real.pi (regenerated j)) k=
      gauss (endpointCenterInt j k).1 (endpointCenterInt j k).2/(scaleNat:ℂ) := by
  rw [partialEval_regenerated_coeff,ite_eq_left hk,endpointCenterInt_sum,
    ←Fin.sum_univ_eq_sum_range (fun n => nominal j (k,(n:ℤ)-20)*phase Real.pi ((n:ℤ)-20))]
  change _= gaussAdd (∑ n : Fin 41, _)/(scaleNat:ℂ)
  rw [map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [phase_pi_sign,nominal]
  have he : ((n.val:ℤ)-20)%2=0 ↔ n.val%2=0 := by omega
  have hG (p : ℤ×ℤ) : gaussAdd p=gauss p.1 p.2 := rfl
  simp only [hG]
  rw [if_congr he rfl rfl]
  split_ifs <;> simp [gauss] <;> ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
