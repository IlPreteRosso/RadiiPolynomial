import RadiiPolynomial.Examples.Marchal.Proof.Center.GammaParam
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

/-! The first, mean and nonlinear gamma rows of the literal residual
at the regenerated centre. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Complex (I)
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

set_option maxHeartbeats 1100000
set_option exponentiation.threshold 1024

abbrev embed : Parameters →A[ℂ] Family := embSnd timeWeight parameterWeight

theorem embed_paramSynth (N : ℕ) (f : ℤ → ℂ) :
    embed (paramSynth N f) = rectangle 0 N (fun p => f p.2) := by
  unfold paramSynth rectangle
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.mul_zero,Nat.zero_add,Finset.sum_range_one]
  rw [single_smul ((i:ℤ)-N),map_smul,embSnd_single,← single_smul]
  rfl

theorem paramSynth_congr {N : ℕ} {f g : ℤ → ℂ} (h : ∀ n : ℤ, n.natAbs≤N → f n=g n) :
    paramSynth N f = paramSynth N g := by
  unfold paramSynth
  apply Finset.sum_congr rfl
  intro i hi
  rw [h]
  have hi' := Finset.mem_range.mp hi
  omega

theorem source_a : timeZero (regenerated 0) = gammaInput aCoeff := by
  rw [source_timeZero,gammaInput_synth]
  apply paramSynth_congr
  intro n hn
  change (scaleNat:ℂ)⁻¹*gauss (sumAt 0 n).1 (sumAt 0 n).2 = _
  rw [(gammaObservationAt hn).1]
  simp [gauss]

theorem source_w : timeZero (regenerated 9) = gammaInput wCoeff := by
  rw [source_timeZero,gammaInput_synth]
  apply paramSynth_congr
  intro n hn
  change (scaleNat:ℂ)⁻¹*gauss (sumAt 9 n).1 (sumAt 9 n).2 = _
  rw [(gammaObservationAt hn).2.1]
  simp [gauss]

private theorem normalized_gauss (a : ℤ) :
    (2*(scaleNat:ℂ))⁻¹ * gauss (2*a) 0 = (scaleNat:ℂ)⁻¹*(a:ℂ) := by
  simp only [gauss,Int.cast_zero,mul_zero,add_zero,Int.cast_mul,Int.cast_ofNat]
  rw [mul_inv_rev]
  ring

theorem exactDelta_one (f : Family) : exactDelta 1 f = delta 1 f := by
  simpa only [Int.cast_one] using exactDelta_eq_delta (1:ℤ) f

theorem source_u1 : timeZero (delta 1 (regenerated 3)) = gammaInput (evenShiftCoeff 4) := by
  rw [← exactDelta_one,source_timeZero_delta,gammaInput_synth]
  apply paramSynth_congr
  intro n hn
  change (2*(scaleNat:ℂ))⁻¹*(gauss (shiftAt 3 n).1.1 (shiftAt 3 n).1.2+
    (Real.sqrt 3:ℂ)*gauss (shiftAt 3 n).2.1 (shiftAt 3 n).2.2) = _
  rw [(gammaObservationAt hn).2.2.1]
  simpa [gauss] using normalized_gauss (evenShiftCoeff 4 n)

theorem source_u2 : timeZero (delta 1 (regenerated 4)) =
    (Real.sqrt 3:ℂ) • gammaInput oddShiftCoeff := by
  rw [← exactDelta_one,source_timeZero_delta,gammaInput_synth]
  unfold paramSynth
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let n : ℤ := (i:ℤ)-20
  have hi' := Finset.mem_range.mp hi
  have hn : n.natAbs≤20 := by dsimp [n]; omega
  change single n ((2*(scaleNat:ℂ))⁻¹ *
    (gauss (shiftAt 4 n).1.1 (shiftAt 4 n).1.2+(Real.sqrt 3:ℂ)*gauss
      (shiftAt 4 n).2.1 (shiftAt 4 n).2.2)) =
    (Real.sqrt 3:ℂ) • single n ((scaleNat:ℂ)⁻¹*(oddShiftCoeff n:ℂ))
  rw [(gammaObservationAt hn).2.2.2.1]
  simp only [show gauss 0 0=0 by simp [gauss],zero_add]
  simp only [show _ = _ from mul_left_comm (2*(scaleNat:ℂ))⁻¹ (Real.sqrt 3:ℂ)
    (gauss (2*oddShiftCoeff n) 0),normalized_gauss]
  rw [single_smul n ((Real.sqrt 3:ℂ)*((scaleNat:ℂ)⁻¹*(oddShiftCoeff n:ℂ))),
    single_smul n ((scaleNat:ℂ)⁻¹*(oddShiftCoeff n:ℂ)),smul_smul]

theorem source_u3 : timeZero (delta 1 (regenerated 5)) = gammaInput (evenShiftCoeff 286) := by
  rw [← exactDelta_one,source_timeZero_delta,gammaInput_synth]
  apply paramSynth_congr
  intro n hn
  change (2*(scaleNat:ℂ))⁻¹*(gauss (shiftAt 5 n).1.1 (shiftAt 5 n).1.2+
    (Real.sqrt 3:ℂ)*gauss (shiftAt 5 n).2.1 (shiftAt 5 n).2.2) = _
  rw [(gammaObservationAt hn).2.2.2.2]
  simpa [gauss] using normalized_gauss (evenShiftCoeff 286 n)

theorem gammaM_parameter : gammaM.value = embed (gDecoded gammaNumerator 100 5) := by
  rw [gDecoded, gamma_polynomial_identity, ← gDecoded, gDecoded_table _ (by rw [input_shape.2]; decide)]
  unfold Model.value
  rw [realize_sum,map_sum]
  have hs : expectedNum.size=201 := input_shape.2
  rw [hs]
  change (∑ j ∈ Finset.range 201, ∑ i ∈ Finset.range 1,
    (single (signedIndex 0 100 i j) (valueCoeff gammaM.data i j) : Family)) = _
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_range_one]
  change _ = embed (single ((j:ℤ)-100) _)
  rw [single_smul ((j:ℤ)-100),map_smul,embSnd_single,← single_smul]
  change single (0,(j:ℤ)-100) (valueCoeff gammaM.data 0 j) =
    single (0,(j:ℤ)-100) ((((scaleNat:ℂ)^5)⁻¹) * (expectedNum[j]?.getD 0:ℂ))
  congr 1
  have hj' : j < 201 := Finset.mem_range.mp hj
  simp [valueCoeff,gammaM,Meaning.leaf,gammaAnchor,make, Nat.cast_pow,
    RadiiPolynomial.PackedPolynomial.Rectangular.grid_coeff,hj',gauss]

private theorem sqrt_smul_sq (v : Parameters) :
    (((Real.sqrt 3:ℂ) • v)^2) = pScalar 3*v^2 := by
  have hs : (Real.sqrt 3:ℂ)^2=3 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  rw [Algebra.smul_def,pScalar,mul_pow,← map_pow,hs]

theorem gammaM_value :
    gammaM.value =
      atTimeZero ((regenerated 9)^2 *
        ((delta 1 (regenerated 3))^2 + (delta 1 (regenerated 4))^2 +
          regenerated 0*(delta 1 (regenerated 5))^2)) - 1 := by
  have h : timeZero ((regenerated 9)^2 *
        ((delta 1 (regenerated 3))^2 + (delta 1 (regenerated 4))^2 +
          regenerated 0*(delta 1 (regenerated 5))^2)) =
      (gammaInput wCoeff)^2 * ((gammaInput (evenShiftCoeff 4))^2 +
        pScalar 3*(gammaInput oddShiftCoeff)^2 +
        gammaInput aCoeff*(gammaInput (evenShiftCoeff 286))^2) := by
    simp only [map_mul,map_pow,map_add,source_w,source_a,source_u1,source_u2,source_u3,sqrt_smul_sq]
  rw [gammaM_parameter,gammaDecoded,atTimeZero,h,map_sub,map_one]

private theorem sumList (f : ℕ → ℤ) : ((List.range 141).map f).sum = ∑ i ∈ Finset.range 141, f i := by
  calc
    _ = ∑ i ∈ (List.range 141).toFinset, f i := (List.sum_toFinset _ List.nodup_range).symm
    _ = _ := by rw [List.toFinset_range]

theorem firstM_value : firstM.value = atTimeZero (regenerated 5) - 1 := by
  let f : ℤ → ℂ := fun n => (scaleNat:ℂ)⁻¹ * gauss (sumAt 5 n).1 (sumAt 5 n).2
  let e : ℤ → ℂ := fun n => if n=0 then 1 else 0
  have hOne : paramSynth 20 e = 1 := by
    apply ext_toRealSeq
    funext n
    rw [paramSynth_coeff,one_eq_single_zero,toRealSeq_single]
    by_cases hn : n=0 <;> simp [hn,e]
  have hsum : paramSynth 20 (fun n => f n - e n) = paramSynth 20 f-paramSynth 20 e := by
    unfold paramSynth
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let n := (j:ℤ)-20
    change single n (f n-e n) = ((single n (f n):Parameters)-single n (e n))
    rw [single_smul n (f n-e n),single_smul n (f n),single_smul n (e n),sub_smul]
  calc
    firstM.value = embed (paramSynth 20 (fun n => f n-e n)) := by
      rw [embed_paramSynth]
      apply ext_toRealSeq
      funext p
      change toRealSeq ((centeredModel 0 20 80 (fun _ n =>
        let modes := (List.range 141).map (fun k => center 5 ((k:ℤ)-70) n)
        ((modes.map Prod.fst).sum - if n=0 then scale else 0, (modes.map Prod.snd).sum))
        (by decide)).value) p = _
      rw [centeredModel_coeff,rectangle_coeff]
      by_cases hp : indexed 0 20 p
      · rw [ite_eq_left hp,ite_eq_left hp]
        change ((2:ℂ)^80)⁻¹ * gauss
          (((((List.range 141).map (fun k : ℕ => center 5 ((k:ℤ)-70) p.2)).map Prod.fst).sum) -
            (if p.2=0 then scale else 0))
          ((((List.range 141).map (fun k : ℕ => center 5 ((k:ℤ)-70) p.2)).map Prod.snd).sum) = _
        simp only [List.map_map,Function.comp_def,sumList]
        have h : (scaleNat:ℂ)=(2:ℂ)^80 := by norm_num [scaleNat]
        have hS : (scale:ℂ)=(scaleNat:ℂ) := by norm_num [scale,scaleNat]
        have hNZ : (scaleNat:ℂ)≠0 := by norm_num [scaleNat]
        rw [← h]
        unfold f e
        have hB : band 5 = 70 := rfl
        simp only [sumAt,hB,gauss,Int.cast_sub,show 2*(70:ℕ)+1=141 by decide]
        by_cases hn : p.2=0
        · simp only [hn,ite_true,hS]
          push_cast
          field_simp [hNZ]
          abel
        · simp [hn]
      · simp [hp]
    _ = _ := by
      rw [hsum,hOne,map_sub,map_one,atTimeZero,source_timeZero]
      rfl

theorem meanM_value : meanM.value = timeMean (regenerated 3) := by
  apply ext_toRealSeq
  funext p
  unfold timeMean
  rw [toRealSeq_diagCLM,regenerated_coeff]
  change toRealSeq ((centeredModel 0 20 80 (fun _ n=>center 3 0 n) (by decide)).value) p = _
  rw [centeredModel_coeff]
  have he : indexed 0 20 p ↔ p.1=0 ∧ p.2.natAbs≤20 := by
    rw [indexed_iff_abs]
    simp
  have hs : (scaleNat:ℂ)=(2:ℂ)^80 := by norm_num [scaleNat]
  by_cases hp : p.1=0
  · simp [indexed,hp,nominal,hs]
  · simp [he,hp]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
