import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.EvenColumnFacts
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ParameterAction

/-! Turn the signed raw multiplier mass and inverse-column masses into
the actual Banach norm of each snapped nonlinear derivative column. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators
set_option maxRecDepth 4096

private def bRow (k : ℤ) : Family :=
  ofRationalTable multiplierBox (fun n => (derivativeCoeff k n.2.1 n.2.2 : ℚ)/derivativeDenom)

private theorem multiplierBox_mem (k n m : ℤ) :
    (k,n,m) ∈ multiplierBox ↔ k=0 ∧ n.natAbs≤50 ∧ m.natAbs≤50 := by
  have h (s : ℤ) : (-50≤s ∧ s≤50) ↔ s.natAbs≤50 := by
    rw [← abs_le,Int.abs_eq_natAbs]
    exact_mod_cast (Iff.rfl : s.natAbs≤50 ↔ s.natAbs≤50)
  simp only [multiplierBox,Finset.mem_product,Finset.mem_Icc,Finset.mem_singleton,h]

private theorem bRow_coeff (a k n m : ℤ) :
    toRealSeq (bRow a) (k,n,m) =
      if k=0 then (derivativeCoeff a n m:ℂ)/derivativeDenom else 0 := by
  simp only [bRow,ofRationalTable_coeff,multiplierBox_mem]
  by_cases hk : k=0
  · rw [ite_eq_left hk]
    by_cases hn : n.natAbs≤50 ∧ m.natAbs≤50
    · simp only [hk,hn.1,hn.2,eq_self,and_self,ite_true,Rat.cast_div,Rat.cast_intCast,
        Complex.ofReal_div,Complex.ofReal_intCast]
    · have hh : ¬(a.natAbs≤40 ∧ n.natAbs≤50 ∧ m.natAbs≤50) := by omega
      simp [hk,hn,derivativeCoeff]
  · simp [hk]

private theorem bMass_even (k : ℤ) :
    signedMultiplierMass (k.natAbs:ℤ)=signedMultiplierMass k := by
  unfold signedMultiplierMass
  simp [derivativeCoeff,Int.natAbs_abs]

private theorem bRow_norm (k : ℤ) : ‖bRow k‖ = (signedBAt k:ℝ) := by
  rw [bRow,fixedDiv_norm multiplierBox _ (by norm_num [derivativeDenom,scale])]
  change (signedMultiplierMass k:ℝ) = (signedBAt k:ℝ)
  by_cases h : k.natAbs≤40
  · have hs : k.natAbs < 41 := by omega
    rw [signedBAt]
    change (signedMultiplierMass k:ℝ) =
      (((Array.ofFn fun j : Fin 41 => signedMultiplierMass j.val)[k.natAbs]?.getD 0 : ℚ):ℝ)
    rw [Array.getElem?_ofFn,dite_eq_left hs,Option.getD_some,bMass_even]
  · have he : signedMultiplierMasses[k.natAbs]? = none := by
      simp [signedMultiplierMasses]; omega
    rw [signedBAt,he,Option.getD_none,Rat.cast_zero]
    have hz (p : Grid) : derivativeCoeff k p.2.1 p.2.2 = 0 := by
      simp only [derivativeCoeff, h, false_and, ite_eq_right not_false]
    simp [signedMultiplierMass,hz]

private theorem row_response (j k : ℕ) :
    projectRow (k:ℤ) (multiplierResponse j) =
      bRow ((k:ℤ)-j) + (if j=0 then 0 else bRow ((k:ℤ)+j)) := by
  apply ext_toRealSeq
  funext x
  rcases x with ⟨a,n,m⟩
  rw [projectRow_coeff,multiplierResponse_coeff,toRealSeq_add,Pi.add_apply,
    bRow_coeff]
  by_cases h0 : j=0
  · simp only [ite_eq_left h0,toRealSeq_zero,Pi.zero_apply,add_zero,Int.natAbs_natCast]
  · simp only [ite_eq_right h0,bRow_coeff,Int.natAbs_natCast,Int.cast_add,add_div]
    by_cases ha : a=0 <;> simp [ha]

theorem response_row_norm (j k : ℕ) :
    ‖projectRow (k:ℤ) (multiplierResponse j)‖ ≤
      ((signedBAt ((k:ℤ)-j)+(if j=0 then 0 else signedBAt ((k:ℤ)+j)) : ℚ):ℝ) := by
  rw [row_response,Rat.cast_add]
  refine (norm_add_le _ _).trans ?_
  rw [bRow_norm]
  by_cases h0 : j=0
  · simp [h0]
  · rw [ite_eq_right h0,ite_eq_right h0,bRow_norm]

private theorem responseRow_band (j k : ℕ) : SpatialBand 0 (projectRow (k:ℤ) (multiplierResponse j)) := by
  intro n hn
  rw [projectRow_coeff,ite_eq_right (by intro h; simp [h] at hn)]

theorem multiplierResponse_assembled (j : ℕ) :
    multiplierResponse j = assembleRows (j+40) (fun k => projectRow (k:ℤ) (multiplierResponse j)) := by
  apply ext_toRealSeq
  funext p
  rcases p with ⟨k,n,m⟩
  rw [assembleRows_coeff _ _ (fun d a b => toRealSeq (multiplierResponse j) ((d:ℤ),a,b))
    (fun d k a b => projectRow_coeff (d:ℤ) (multiplierResponse j) (k,a,b))]
  by_cases hk : k.natAbs≤j+40
  · rw [ite_eq_left hk,multiplierResponse_coeff,multiplierResponse_coeff,Int.natAbs_natCast]
  · rw [ite_eq_right hk,multiplierResponse_coeff]
    have h₁ : 40<((k.natAbs:ℤ)-j).natAbs := by
      have hn : 0≤(k.natAbs:ℤ)-j := by omega
      have he := Int.natAbs_of_nonneg hn
      omega
    have h₂ : 40<((k.natAbs:ℤ)+j).natAbs := by
      have hn : 0≤(k.natAbs:ℤ)+j := by positivity
      have he := Int.natAbs_of_nonneg hn
      omega
    have h₁' : ¬(((k.natAbs:ℤ)-j).natAbs≤40 ∧ n.natAbs≤50 ∧ m.natAbs≤50) := by omega
    have h₂' : ¬(((k.natAbs:ℤ)+j).natAbs≤40 ∧ n.natAbs≤50 ∧ m.natAbs≤50) := by omega
    rw [derivativeCoeff,ite_eq_right h₁']
    simp only [derivativeCoeff,ite_eq_right h₂',ite_self,add_zero,Int.cast_zero,zero_div]

theorem snappedForcing_bound (j : ℕ) :
    ‖snappedInverse (multiplierResponse j)‖ ≤ (signedForcingMass j:ℝ) := by
  conv_lhs => rw [multiplierResponse_assembled j,assembleRows,map_sum]
  have hc : ∀ k : ℕ, snappedInverse (evenSpatialAtom k * projectRow (k:ℤ) (multiplierResponse j)) =
      snappedInverse (evenSpatialAtom k) * projectRow (k:ℤ) (multiplierResponse j) :=
    fun k => snapped_mul_parameter _ _ (responseRow_band j k)
  simp only [hc,signedForcingMass,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  exact (norm_mul_le _ _).trans
    (mul_le_mul (snappedInverse_even_bound k) (response_row_norm j k) (norm_nonneg _)
      ((norm_nonneg _).trans (snappedInverse_even_bound k)))

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
