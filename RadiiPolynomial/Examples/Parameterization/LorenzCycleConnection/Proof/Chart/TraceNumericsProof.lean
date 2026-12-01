import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FrozenDataAgreement

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FiniteChart

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceDistance

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.CheckedConnectionAssembly

/-! Quantitative coefficient comparison with the exact signed
reference consumed by the matching theorem. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial RadiiPolynomial.lpOneAlg Finset
open RadiiPolynomial.Fourier

private theorem refMode_inj : Function.Injective refMode := by
  intro a b h
  apply Fin.ext
  unfold refMode at h
  omega

private theorem refMode_bound (k : Fin 601) : (refMode k).natAbs≤300 := by
  have hk := k.isLt
  unfold refMode
  omega

private theorem refMode_covers {k : ℤ} (hk : k.natAbs≤300) : k∈Set.range refMode := by
  let z : Fin 601 := ⟨(k+300).toNat,by omega⟩
  exact ⟨z,by change (((k+300).toNat:ℤ)-300)=k;omega⟩

theorem approximate_summable (o : Label) : Summable fun n => ‖approximate o n‖ := by
  apply summable_of_ne_finset_zero (s:=range 23)
  intro n hn
  have h : 22<n := by simp only [mem_range] at hn;omega
  simp [approximate_above_degree o h]

def collapsedCenter (o : Label) (i : Fin 3) : ℤ→ℂ :=
  collapsed chartNu (joinLayers chartNu (approximate o) (approximate_summable o) i) (selectedNormal o)

private def signedMode (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) : GI :=
  if o == .ab && n%2==1 then -(approx (chartData o) n i.val k) else approx (chartData o) n i.val k

private theorem sign_mode_cast (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) :
    ((signedMode o n i k:GI):ℂ) =
      ((selectedNormal o:ℝ):ℂ)^n*((approx (chartData o) n i.val k:GI):ℂ) := by
  cases o with
  | aab => simp [signedMode,selectedNormal]
  | ab =>
    have h : (((selectedNormal .ab:ℝ):ℂ))=(-1:ℂ) := by norm_num [selectedNormal]
    rw [h,neg_one_pow_eq_pow_mod_two]
    by_cases hh : n%2=1
    · simp [signedMode,hh]
    · have hz : n%2=0 := by omega
      simp [signedMode,hz]

private theorem collapsedCenter_coeff (o : Label) (i : Fin 3) (k : ℤ) :
    collapsedCenter o i k=(((∑ n : Fin 23,signedMode o n.val i k):GI):ℂ)/(scale:ℂ) := by
  unfold collapsedCenter collapsed
  simp only [coeff_joinLayers]
  rw [tsum_eq_sum (s:=range 23) (by
    intro n hn
    rw [approximate_above_degree o (by simp only [mem_range] at hn;omega)]
    simp [coeff,PiLp.zero_apply,toRealSeq_zero])]
  simp only [approximate_rows]
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [map_sum,Finset.sum_div]
  apply sum_congr rfl
  intro n _
  rw [sign_mode_cast,mul_div_assoc]

private theorem collapsed_frozen_support (o : Label) (i : Fin 3) (k : ℤ) (hk : 300<k.natAbs) :
    collapsedCenter o i k-referenceCoeff (boundary o) i k=0 := by
  rw [collapsedCenter_coeff,frozen_ref_support _ _ _ (by omega)]
  have hs : ∀ n, signedMode o n i k=0 := by
    intro n
    unfold signedMode approx
    simp [show ¬k.natAbs≤100 by omega]
  simp only [hs,Finset.sum_const_zero,map_zero,zero_div,sub_zero]

theorem center_diff_weight_summable (o : Label) (i : Fin 3) :
    Summable (fun k => ‖collapsedCenter o i k-referenceCoeff (boundary o) i k‖*nu k) := by
  apply summable_of_ne_finset_zero (s:=Icc (-300:ℤ) 300)
  intro k hk
  have h : 300<k.natAbs := by simp only [mem_Icc] at hk;omega
  simp [collapsed_frozen_support o i k h]

theorem weighted_center_displacement (o : Label) (i : Fin 3) :
    (∑' k,‖collapsedCenter o i k-referenceCoeff (boundary o) i k‖*nu k)≤
      (centeredDifference o:ℝ) := by
  let g := fun k => ‖collapsedCenter o i k-referenceCoeff (boundary o) i k‖*nu k
  have hg : Function.support g⊆Set.range refMode := by
    intro k hk
    apply refMode_covers
    by_contra hn
    exact hk (by simp [g,collapsed_frozen_support o i k (lt_of_not_ge hn)])
  change (∑' k,g k)≤_
  rw [←refMode_inj.tsum_eq hg,tsum_fintype]
  let V (k : Fin 601) (j : Fin 3) := (∑ n : Fin 23,signedMode o n.val j (refMode k))-importedReference o j k
  have h (k : Fin 601) :
      g (refMode k)≤
        ((up (refMode k)*exactCap (V k i):ℕ):ℝ)/((massGrid*scale:ℕ):ℝ) := by
    unfold g
    rw [collapsedCenter_coeff,exact_frozen_coeff,←sub_div,←map_sub,mul_comm]
    exact productWeight_bound (refMode_bound k) (V k i) _ (by norm_num [scale])
  apply (sum_le_sum fun k _=>h k).trans
  have hg (k : Fin 601) : up (refMode k)*exactCap (V k i)≤
      ∑ j : Fin 3,up (refMode k)*exactCap (V k j) :=
    single_le_sum (f:=fun j : Fin 3=>up (refMode k)*exactCap (V k j))
      (fun _ _=>Nat.zero_le _) (mem_univ i)
  have hG (k : Fin 601) :
      ((up (refMode k)*exactCap (V k i):ℕ):ℝ)/((massGrid*scale:ℕ):ℝ)≤
        ((∑ j : Fin 3,up (refMode k)*exactCap (V k j):ℕ):ℝ)/((massGrid*scale:ℕ):ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hg k
  refine (sum_le_sum fun k _=>hG k).trans_eq ?_
  simp only [←sum_div,←Nat.cast_sum,centeredDifference,Rat.cast_div,Rat.cast_natCast,V,refMode,
    signedMode,importedReference]

private theorem raw_moment (o : Label) (i : Fin 3) (d : ℕ) :
    (∑' k : ℤ, (k.natAbs:ℝ)^d*‖referenceCoeff (boundary o) i k‖)≤
      (refMoment o d:ℝ) := by
  let g := fun k : ℤ => (k.natAbs:ℝ)^d*‖referenceCoeff (boundary o) i k‖
  have hg : Function.support g⊆Set.range refMode := by
    intro k hk
    apply refMode_covers
    by_contra hn
    exact hk (by simp [g,frozen_ref_support _ _ _ (by omega : 70<k.natAbs)])
  change (∑' k,g k)≤_
  rw [←refMode_inj.tsum_eq hg,tsum_fintype]
  have hi (k : Fin 601) :
      g (refMode k)≤((((refMode k).natAbs)^d*exactCap (importedReference o i k):ℕ):ℝ)/(scale:ℝ) := by
    unfold g
    rw [exact_frozen_coeff,norm_div,Complex.norm_natCast]
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (exactCap_sound (importedReference o i k)) (Nat.cast_nonneg scale))
      (pow_nonneg (Nat.cast_nonneg (refMode k).natAbs : (0:ℝ)≤(refMode k).natAbs) d)
    refine h.trans_eq ?_
    push_cast
    ring
  apply (sum_le_sum fun k _=>hi k).trans
  have hg (k : Fin 601) : ((refMode k).natAbs)^d*exactCap (importedReference o i k)≤
      ∑ j : Fin 3,((refMode k).natAbs)^d*exactCap (importedReference o j k) :=
    single_le_sum (f:=fun j : Fin 3=>((refMode k).natAbs)^d*exactCap (importedReference o j k))
      (fun _ _=>Nat.zero_le _) (mem_univ i)
  have hG (k : Fin 601) :
      ((((refMode k).natAbs)^d*exactCap (importedReference o i k):ℕ):ℝ)/(scale:ℝ)≤
      ((∑ j : Fin 3,((refMode k).natAbs)^d*exactCap (importedReference o j k):ℕ):ℝ)/(scale:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hg k
  refine (sum_le_sum fun k _=>hG k).trans_eq ?_
  simp only [←sum_div,←Nat.cast_sum,refMoment,Rat.cast_div,Rat.cast_natCast,refMode,importedReference]

theorem reference_first_moment (o : Label) (i : Fin 3) :
    (∑' k, ‖derivCoeff (referenceCoeff (boundary o) i) k‖)≤(refMoment o 1:ℝ) := by
  simpa only [norm_derivCoeff,pow_one] using raw_moment o i 1

theorem reference_second_moment (o : Label) (i : Fin 3) :
    (∑' k, ‖derivCoeff (derivCoeff (referenceCoeff (boundary o) i)) k‖)≤(refMoment o 2:ℝ) := by
  simpa only [norm_derivCoeff,pow_two,mul_assoc] using raw_moment o i 2

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
