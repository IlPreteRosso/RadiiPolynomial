import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.SnappedDefect
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.ExceptionalTail

/-! Interpret the signed exceptional head and bound its remaining tail. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Box RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators
set_option maxRecDepth 4096

private def derivativeRow (j k : ℕ) := projectRow (k:ℤ) (rawJacColumn j)
private def inverseAppliedRows (j i : ℕ) : Family :=
  ∑ k ∈ Finset.range 21, inverseParamRow i k * derivativeRow j k

private theorem derivativeRow_band (j k : ℕ) : SpatialBand 0 (derivativeRow j k) := by
  intro n hn
  rw [derivativeRow,projectRow_coeff,ite_eq_right (by intro h; simp [h] at hn)]

private theorem snappedInverse_derivativeHead (j : ℕ) :
    snappedInverse (derivativeHead j) = (scale:ℂ)⁻¹ • assembleRows 20 (inverseAppliedRows j) := by
  unfold derivativeHead assembleRows
  rw [map_sum]
  calc
    _ = ∑ k ∈ Finset.range 21,
      ((scale:ℂ)⁻¹ • assembleRows 20 (fun i => inverseParamRow i k)) * derivativeRow j k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k≤20 := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
      change snappedInverse (evenSpatialAtom k * derivativeRow j k) = _
      rw [snapped_mul_parameter _ _ (derivativeRow_band _ _),snappedInverse_evenRows _ hk']
    _ = (scale:ℂ)⁻¹ • ∑ k ∈ Finset.range 21, ∑ i ∈ Finset.range 21,
      evenSpatialAtom i * (inverseParamRow i k * derivativeRow j k) := by
      simp only [assembleRows,smul_mul_assoc,Finset.sum_mul,mul_assoc,Finset.smul_sum]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      simp only [inverseAppliedRows,Finset.mul_sum]

private theorem assembled_exception_head (e : Fin 8) :
    assembleRows 20 (exceptionalRow e) =
      (defectDenom:ℂ) • evenSpatialAtom (actualJ e) -
        (derivativeDenom:ℂ) • assembleRows 20 (inverseAppliedRows (actualJ e)) := by
  classical
  let j := actualJ e
  have hj : j≤20 := (actualJ_le e).trans (by decide)
  have hr (i : ℕ) (hi : i≤20) : exceptionalRow e i =
       (if i=j then (defectDenom:ℂ) • (1:Family) else 0) -
        (derivativeDenom:ℂ) • inverseAppliedRows j i := by
    have h := exceptionalRow_eq e ⟨i,by omega⟩ hj
    change exceptionalRow e i = _ at h
    rw [h,inverseAppliedRows,Finset.smul_sum]
    have he : ∑ k ∈ Finset.range 21,
        inverseParamRow i k * ((derivativeDenom:ℂ) • projectRow (k:ℤ) (rawJacColumn j)) =
        ∑ k ∈ Finset.range 21, (derivativeDenom:ℂ) •
          (inverseParamRow i k * derivativeRow j k) := by
      simp only [derivativeRow,mul_smul_comm]
    rw [he]
    congr 1
    split_ifs <;> simp_all
  unfold assembleRows
  change (∑ i ∈ Finset.range 21, evenSpatialAtom i * exceptionalRow e i) = _
  calc
    _ = ∑ i ∈ Finset.range 21, evenSpatialAtom i *
      ((if i=j then (defectDenom:ℂ) • (1:Family) else 0) -
        (derivativeDenom:ℂ) • inverseAppliedRows j i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hr i (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi)]
    _ = _ := by
      simp only [mul_sub,Finset.sum_sub_distrib,mul_smul_comm,←Finset.smul_sum]
      congr 1
      have he (i : ℕ) : evenSpatialAtom i * (if i=j then (defectDenom:ℂ) • (1:Family) else 0) =
          if i=j then (defectDenom:ℂ) • evenSpatialAtom j else 0 := by
        split_ifs with hi
        · simp [hi]
        · simp
      simp_rw [he]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range,show j<21 by omega]
      rfl

private theorem exceptionalHead_semantic (e : Fin 8) :
    exceptionHeadWitness e =
      evenSpatialAtom (actualJ e) - snappedInverse (derivativeHead (actualJ e)) := by
  have hs : (scale:ℂ)≠0 := by norm_num [scale]
  have hd : (defectDenom:ℂ)≠0 := by norm_num [defectDenom,derivativeDenom,scale]
  have hfactor : (defectDenom:ℂ)*(scale:ℂ)⁻¹ = (derivativeDenom:ℂ) := by
    simp only [defectDenom,Int.cast_mul]
    field_simp
  apply smul_right_injective Family hd
  change (defectDenom:ℂ) • exceptionHeadWitness e = (defectDenom:ℂ) • _
  rw [←exceptionalRows_realized,assembled_exception_head,snappedInverse_derivativeHead,
    smul_sub,smul_smul,hfactor]

theorem exceptional_actual_columns (e : Fin 8) :
    ‖(ContinuousLinearMap.id ℂ Family - snappedDG) (evenSpatialAtom (actualJ e))‖ ≤
      0.3*columnWeight (actualJ e) := by
  have hj : actualJ e≤20 := (actualJ_le e).trans (by decide)
  have he : snappedDiagDefect (actualJ e) - snappedInverse (multiplierResponse (actualJ e)) =
      evenSpatialAtom (actualJ e) - snappedInverse (rawJacColumn (actualJ e)) := by
    simp only [snappedDiagDefect,ite_eq_left hj,rawJacColumn,map_add]
    abel
  rw [snappedDefect_response,he,rawJacColumn_split,map_add,← sub_sub,← exceptionalHead_semantic,
    snappedInverse_tail _ (exceptionTail_zeroHead e)]
  have ht := (ContinuousLinearMap.le_opNorm snappedTail (exceptionTailWitness e)).trans
    (mul_le_mul snappedTail_norm (exceptionTailWitness_norm e) (norm_nonneg _) zero_le_one)
  rw [one_mul] at ht
  have h := (norm_sub_le _ _).trans (add_le_add (exceptionHeadWitness_norm e) ht)
  push_cast at h
  rw [←multiplicity_real]
  have hm : (0:ℝ)≤(spatialMultiplicity (actualJ e):ℝ) := by unfold spatialMultiplicity; split_ifs <;> norm_num
  linarith

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
