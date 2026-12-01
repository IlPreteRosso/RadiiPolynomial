import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FiniteResidual

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartEquationLayers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FlatStage

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ActualChartParameters

/-! The actual signed residual is the coefficient residual of the
same finite Taylor center, before applying the mathematical return. -/
noncomputable section
set_option maxRecDepth 4096
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open Finset
open RadiiPolynomial.Parameterization.HomologicalInverse

private def chartCenter (o : Label) : ℕ→Stage chartNu := approximate o

private theorem chartCenter_summable (o : Label) : Summable fun n=>‖chartCenter o n‖ := by
  apply summable_of_ne_finset_zero (s:=range 23)
  intro n hn
  have hh : 22<n := by simp only [mem_range] at hn;omega
  simp [chartCenter,approximate_above_degree o hh]

private def ftCenter (o : Label) (i : Fin 3) : FT chartNu :=
  joinLayers chartNu (chartCenter o) (chartCenter_summable o) i

private theorem finite_layer_product (o : Label) (n m : ℕ) (j : Fin 3) (k : ℤ) :
    toRealSeq (approximate o n 0*approximate o m j) k =
      (∑ q∈Icc (max (-100) (k-100)) (min 100 (k+100)),
        ((approx (chartData o) n 0 q*approx (chartData o) m j.val (k-q):GI):ℂ))/
        (((scale:ℂ))^2) := by
  let S := Icc (-100:ℤ) 100
  let T := Icc (max (-100) (k-100)) (min 100 (k+100))
  rw [mul_comm,toRealSeq_mul_eq_finsum _ _ k S
    (fun q h => by
      change coeff (approximate o n) 0 q=0
      rw [approximate_rows]
      simp [approx,show ¬q.natAbs≤100 by dsimp [S] at h; simp only [mem_Icc] at h;omega])]
  have h1 (q : ℤ) : toRealSeq (approximate o n 0) q=
      ((approx (chartData o) n 0 q:GI):ℂ)/(scale:ℂ) := approximate_rows o n 0 q
  have h2 (q : ℤ) : toRealSeq (approximate o m j) (k-q)=
      ((approx (chartData o) m j.val (k-q):GI):ℂ)/(scale:ℂ) := approximate_rows o m j (k-q)
  simp only [h1,h2,div_mul_div_comm,←pow_two,←sum_div,←map_mul]
  congr 1
  symm
  have hComm (q : ℤ) :
      (approx (chartData o) m j.val (k-q) * approx (chartData o) n 0 q:GI) =
      approx (chartData o) n 0 q * approx (chartData o) m j.val (k-q) := mul_comm _ _
  simp only [hComm]
  apply sum_subset
  · intro q hq
    simp only [S,mem_Icc]
    simp only [mem_Icc,max_le_iff,le_min_iff] at hq
    omega
  · intro q hs ht
    simp only [S,mem_Icc,max_le_iff,le_min_iff] at ht hs
    have hq : ¬(k-q).natAbs≤100 := by omega
    simp [approx,hq]

private theorem polynomial_product_row (o : Label) (n : ℕ) (j : Fin 3) (k : ℤ) :
    toRealSeq (ftSlice chartNu (ftCenter o 0*ftCenter o j) n) k =
      ((directChartProduct (chartData o) j.val n k:GI):ℂ)/(((scale:ℂ))^2) := by
  rw [ftSlice_product,toRealSeq_finset_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ftCenter,slice_joinLayers,chartCenter]
  let N := Icc (n-22) (min n 22)
  have hT : (∑ p∈N, toRealSeq (approximate o p 0*approximate o (n-p) j) k)=
      ∑ p∈range (n+1),toRealSeq (approximate o p 0*approximate o (n-p) j) k := by
    apply sum_subset
    · intro q hf
      simp only [N,mem_Icc,le_min_iff] at hf
      apply mem_range.mpr
      omega
    · intro q hf hn
      simp only [N,mem_Icc,le_min_iff] at hn
      have h := mem_range.mp hf
      by_cases hq : q≤22
      · have h' : 22<n-q := by omega
        rw [approximate_above_degree o h',PiLp.zero_apply,mul_zero,toRealSeq_zero,Pi.zero_apply]
      · rw [approximate_above_degree o (lt_of_not_ge hq),PiLp.zero_apply,zero_mul,toRealSeq_zero,Pi.zero_apply]
  rw [←hT]
  simp only [finite_layer_product,←sum_div,directChartProduct,map_sum]
  rfl

private theorem approximateCenterL0 (o : Label) : approximate o 0 = centerLayer o := by
  apply stage_ext
  intro i k
  rw [approximate_rows,zero_level_center]
  by_cases hk : k.natAbs≤100
  · let p : Width := ⟨(k+100).toNat,by omega⟩
    have hp : fourierMode p=k := by dsimp [fourierMode,p];omega
    have hh := imported_lead_rows o 0 i p
    rw [hp] at hh
    rw [show (0:ℕ)=(0:Fin 2).val from rfl,hh]
  · simp [approx,fieldAt,hk]

private def linearRow (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) : ℂ :=
  let C := approximate o n
  if i=0 then 10*(coeff C 1 k-coeff C 0 k)
  else if i=1 then 28*coeff C 0 k-coeff C 1 k
  else -(8/3:ℂ)*coeff C 2 k

private def productRow (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) : ℂ :=
  if i=0 then 0 else if i=1 then
    -(((directChartProduct (chartData o) 2 n k:GI):ℂ)/((scale:ℂ)^2))
  else
    ((directChartProduct (chartData o) 1 n k:GI):ℂ)/((scale:ℂ)^2)

private theorem finite_linear_numerator (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) :
    denominator (actualReferenceFrequency o:ℝ) (nominalRate o) n k*coeff (approximate o n) i k -
      linearRow o n i k =
      ((baseNumerator (frequency (center o)) (exponent (center o)) (chartData o) n i.val k:GI):ℂ)/
        ((3*scale^2:ℕ):ℂ) := by
  have hs : (scale:ℂ)≠0 := by norm_num [scale]
  let v : GI := ⟨(n:ℤ)*exponent (center o),k*frequency (center o)⟩
  have hd : denominator (actualReferenceFrequency o:ℝ) (nominalRate o) n k =
      (v:ℂ)/(scale:ℂ) := by
    simp [v,denominator,actualReferenceFrequency,nominalRate,GaussianInt.toComplex_def',
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast]
    ring
  rw [hd]
  fin_cases i <;>
    simp only [linearRow,approximate_rows,baseNumerator,show (0:Fin 3).val=0 from rfl,
      show (1:Fin 3).val=1 from rfl,show (2:Fin 3).val=2 from rfl,ite_true] <;>
    simp [map_sub,map_add,map_mul,map_ofNat,GaussianInt.toComplex_def',v,Nat.cast_mul,Nat.cast_pow] <;>
    field_simp [hs] <;> ring

private theorem coeff_const_mul (r : ℂ) (a : FT chartNu) (n : ℕ) (k : ℤ) :
    toRealSeq ((algebraMap ℂ (FT chartNu) r)*a) (n,k)=r*toRealSeq a (n,k) := by
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,toRealSeq_smul,Pi.smul_apply,smul_eq_mul]

private theorem numerical_field_row (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) :
    toRealSeq (fieldFT chartNu (ftCenter o) i) (n,k)=
      linearRow o n i k+productRow o n i k := by
  have h (j : Fin 3) : toRealSeq (ftCenter o j) (n,k)=coeff (approximate o n) j k := rfl
  have hp (j : Fin 3) :
      toRealSeq (ftCenter o 0*ftCenter o j) (n,k)=
      ((directChartProduct (chartData o) j.val n k:GI):ℂ)/((scale:ℂ)^2) :=
    polynomial_product_row o n j k
  fin_cases i
  · change toRealSeq (10*(ftCenter o 1-ftCenter o 0)) (n,k)=_
    rw [show (10:FT chartNu)=algebraMap ℂ (FT chartNu) 10 by rw [map_ofNat],coeff_const_mul]
    simp [linearRow,productRow,toRealSeq_sub,Pi.sub_apply,h]
  · change toRealSeq (ftCenter o 0*(28-ftCenter o 2)-ftCenter o 1) (n,k)=_
    rw [mul_sub,mul_comm (ftCenter o 0) (28:FT chartNu),
      show (28:FT chartNu)=algebraMap ℂ (FT chartNu) 28 by rw [map_ofNat]]
    rw [toRealSeq_sub,Pi.sub_apply,toRealSeq_sub,Pi.sub_apply,coeff_const_mul,hp 2,h 0,h 1]
    simp [linearRow,productRow]; ring
  · change toRealSeq (ftCenter o 0*ftCenter o 1-(8/3:ℂ) • ftCenter o 2) (n,k)=_
    rw [toRealSeq_sub,Pi.sub_apply,hp 1,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,h 2]
    simp [linearRow,productRow]; ring

private theorem field_rows (o : Label) (n : ℕ) (hn : 0<n) (i : Fin 3) (k : ℤ) :
    coeff (linearization chartNu (centerLayer o) (approximate o n)) i k +
      coeff (forcing chartNu (approximate o) n) i k = linearRow o n i k+productRow o n i k := by
  have hi := numerical_field_row o n i k
  have hf := field_positive_section chartNu (chartCenter o) (chartCenter_summable o) hn i
  change toRealSeq (ftSlice chartNu (fieldFT chartNu
     (joinLayers chartNu (chartCenter o) (chartCenter_summable o)) i) n) k=_ at hi
  rw [hf] at hi
  rw [←approximateCenterL0 o]
  simpa only [chartCenter,coeff,PiLp.add_apply,toRealSeq_add,Pi.add_apply] using hi

private theorem base_zero_high (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ) (hn : 22<n) :
    ((baseNumerator (frequency (center o)) (exponent (center o)) (chartData o) n i.val k:GI):ℂ)/
      ((3*scale^2:ℕ):ℂ)=0 := by
  rw [←finite_linear_numerator]
  simp [linearRow,approximate_above_degree o hn,coeff,PiLp.zero_apply,toRealSeq_zero]

private theorem compact_residual_row (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ)
    (hn : n<45) (hk : k.natAbs≤200) :
    coeff (residualStage o n) i k =
      ((baseNumerator (frequency (center o)) (exponent (center o)) (chartData o) n i.val k:GI):ℂ)/
        ((3*scale^2:ℕ):ℂ)-productRow o n i k := by
  let q : Fin 401 := ⟨(k+200).toNat,by omega⟩
  have he : wideMode q=k := by change (((k+200).toNat:ℤ)-200)=k;omega
  have hr := residualStage_coeff o n i q hn
  rw [residualNumerator_direct o n i q hn,he] at hr
  have hbase :
      (((if n≤22 then baseNumerator (frequency (center o)) (exponent (center o))
        (chartData o) n i.val k else 0:GI):ℂ))/((3*scale^2:ℕ):ℂ) =
      ((baseNumerator (frequency (center o)) (exponent (center o)) (chartData o) n i.val k:GI):ℂ)/
        ((3*scale^2:ℕ):ℂ) := by
    by_cases h : n≤22
    · simp [h]
    · rw [ite_eq_right h,map_zero,zero_div,base_zero_high _ _ _ _ (lt_of_not_ge h)]
  rw [hr,map_add,add_div,hbase]
  fin_cases i <;>
    simp [productRow,map_mul,map_ofNat,map_neg, Nat.cast_mul,Nat.cast_pow] <;>
    field_simp [show (scale:ℂ)≠0 by norm_num [scale]]; ring

private theorem wide_residual_row_zero (o : Label) (n : ℕ) (i : Fin 3) (k : ℤ)
    (hn : n<45) (hk : 200<k.natAbs) :
    coeff (residualStage o n) i k=0 := by
  change toRealSeq (if n<45 then _ else (0:Layer chartNu)) k=0
  rw [ite_eq_left hn,toRealSeq_finset_sum]
  apply sum_eq_zero
  intro p _
  have hP := p.isLt
  have hp : k≠wideMode p := by dsimp [wideMode];omega
  simp [toRealSeq_single,hp]

theorem reference_residual_rows (o : Label) {n : ℕ} (hn : 2≤n) :
    HomologicalEq (actualReferenceFrequency o:ℝ) (nominalRate o) n
      (linearization chartNu (centerLayer o)) (approximate o n)
      (forcing chartNu (approximate o) n+residualStage o n) := by
  intro i k
  have hSum :
      coeff (forcing chartNu (approximate o) n+residualStage o n) i k =
        coeff (forcing chartNu (approximate o) n) i k+coeff (residualStage o n) i k := by
    simp [coeff,PiLp.add_apply,toRealSeq_add,Pi.add_apply]
  rw [hSum]
  have hF := field_rows o n (by omega) i k
  by_cases hN : n<45
  · by_cases hK : k.natAbs≤200
    · rw [compact_residual_row o n i k hN hK,←finite_linear_numerator]
      linear_combination -hF
    · rw [wide_residual_row_zero o n i k hN (lt_of_not_ge hK),add_zero]
      have hC (j : Fin 3) : coeff (approximate o n) j k=0 := by
        rw [approximate_rows]
        simp [approx,show ¬k.natAbs≤100 by omega]
      have hP (j : ℕ) : directChartProduct (chartData o) j n k=0 := by
        unfold directChartProduct
        apply sum_eq_zero
        intro m hm
        apply sum_eq_zero
        intro t ht
        simp only [mem_Icc,le_min_iff,max_le_iff] at ht
        exfalso
        omega
      have hL : linearRow o n i k=0 := by simp [linearRow,hC]
      have hP' : productRow o n i k=0 := by simp [productRow,hP]
      rw [hC]
      rw [hL,hP'] at hF
      linear_combination -hF
  · have hz : approximate o n=0 := approximate_above_degree o (by omega)
    have hr : residualStage o n=0 := by simp [residualStage,hN,Pi.zero_def]
    have hf : forcing chartNu (approximate o) n=0 := by
      unfold forcing
      apply sum_eq_zero
      intro q hq
      have he := mem_antidiagonal.mp hq
      by_cases hh : q.1≤22
      · rw [approximate_above_degree o (show 22<q.2 by omega)]
        split_ifs
        · apply stage_ext
          intro j k
          fin_cases j <;> simp [coeff,stageQuad,PiLp.zero_apply,toRealSeq_zero]
        · rfl
      · rw [approximate_above_degree o (lt_of_not_ge hh)]
        split_ifs
        · apply stage_ext
          intro j k
          fin_cases j <;> simp [coeff,stageQuad,PiLp.zero_apply,toRealSeq_zero]
        · rfl
    simp [hz,hr,hf,coeff,toRealSeq_zero]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
