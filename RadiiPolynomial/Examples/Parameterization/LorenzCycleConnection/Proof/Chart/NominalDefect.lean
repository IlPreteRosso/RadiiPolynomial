import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NominalColumns

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleDerivativeBounds

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleInjection

/-! The nominal full-space defect by covered columns: a head column is the nominal head
coordinates plus the off-head kernel, a tail column is the nominal diagonal plus the
kernel, and the tail symbol cancels the diagonal. Zero detection for each sampled order
follows from the defect. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

private theorem return_scaled (o : Label) (n : ℕ) (p : Fin 3×ℤ) (z : ℂ) :
    flatReturn o n (single p z)=z • flatReturn o n (single p 1) := by
  have h : (single p z:WeakStage chartNu)=z • single p 1 := by
    apply ext_toRealSeq
    funext q
    rw [toRealSeq_single,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,toRealSeq_single]
    by_cases h : q=p <;> simp [h]
  rw [h,map_smul]

private theorem tail_off_column (o : Label) (n : ℕ) (p : Fin 3×ℤ) (hp : flatHead p=none) :
    flatReturn o n (kernelColumn o p)=offColumn o n p := by
  have hK : 100<p.2.natAbs := by by_contra h; simp [flatHead,not_lt.mp h] at hp
  simp only [kernelColumn,offColumn,map_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro i _
  rw [offTerm,ite_eq_left (Or.inr hK),return_scaled]

/-- The off-head kernel of a nominal column: the kernel atoms that `offColumn` returns. -/
private def offSource (o : Label) (p : Fin 3×ℤ) : WeakStage chartNu :=
  ∑ q : Width, ∑ i : Fin 3,
    let m := (q.val:ℤ)-100
    let t := (i,p.2+m)
    if 100<t.2.natAbs ∨ 100<p.2.natAbs then single t (kernelValue o i p.1 m) else 0

private theorem offSource_return (o : Label) (n : ℕ) (p : Fin 3×ℤ) :
    flatReturn o n (offSource o p)=offColumn o n p := by
  simp only [offSource,offColumn,offTerm,map_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  split_ifs
  · exact return_scaled o n _ _
  · exact map_zero _

private theorem offSource_head (o : Label) (j i : Key) :
    toRealSeq (offSource o (atKey j)) (atKey i)=0 := by
  have hj := atKey_supported j
  have hi := atKey_supported i
  simp only [offSource,toRealSeq_finset_sum]
  refine sum_eq_zero fun q _ => sum_eq_zero fun k _ => ?_
  split_ifs with h
  · rw [toRealSeq_single,ite_eq_right]
    intro he
    have h2 := congrArg Prod.snd he
    dsimp only at h2
    omega
  · rw [toRealSeq_zero,Pi.zero_apply]

private theorem offSource_tail (o : Label) (p q : Fin 3×ℤ) (hq : flatHead q=none) :
    toRealSeq (offSource o p) q=toRealSeq (kernelColumn o p) q := by
  have hK : 100<q.2.natAbs := by by_contra h; simp [flatHead,not_lt.mp h] at hq
  simp only [offSource,kernelColumn,toRealSeq_finset_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [toRealSeq_zero,Pi.zero_apply,toRealSeq_single,ite_eq_right]
    rintro rfl
    exact h (Or.inl hK)

def nominalDefect (o : Label) (n : ℕ) : FlatStage chartNu→L[ℂ]FlatStage chartNu :=
  1-(flatReturn o n).comp
      ((weakHomological chartNu (nominalOmega (center o)) (nominalEll (center o)) n
        (linearization chartNu (centerLayer o))).comp
          (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem nominal_defect_bound (o : Label) (n : ℕ)
    (hSafe : ∀ i : Key, ∀ j : Fin 3, safe (GProduct (inverseMatrix o n) (center o) i.val j.val)) :
    ‖nominalDefect o n‖≤(headBound (headMasses (inverseMatrix o n) (center o) n):ℝ)+
       max (nearBound (center o) (allColumnMasses (inverseMatrix o n)) n:ℝ) (farBound (center o) n:ℝ) := by
  let H := (headBound (headMasses (inverseMatrix o n) (center o) n):ℝ)
  let T := max (nearBound (center o) (allColumnMasses (inverseMatrix o n)) n:ℝ) (farBound (center o) n:ℝ)
  have hH : 0≤H := Rat.cast_nonneg.mpr (headBound_nonneg (headMasses (inverseMatrix o n) (center o) n))
  have hf : (0:ℝ)≤(farBound (center o) n:ℝ) := Rat.cast_nonneg.mpr (archive_far_nonneg o n)
  have hT : 0≤T := hf.trans (le_max_right _ _)
  have hw (q : Fin 3×ℤ) : 0≤flatWeight chartNu q := pow_nonneg chartNu.coe_pos.le _
  have ho (q : Fin 3×ℤ) : ‖offColumn o n q‖≤T*flatWeight chartNu q := by
    by_cases h : q.2.natAbs≤200
    · exact (near_column_cost o n q h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw q))
    · exact (far_column_cost o n q (lt_of_not_ge h)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw q))
  let M := rawInverseMatrix (inverseMatrix o n)
  let N := rawFieldMatrix o n
  let F : FlatStage chartNu→L[ℂ]WeakStage chartNu :=
    (weakHomological chartNu (nominalOmega (center o)) (nominalEll (center o)) n
      (linearization chartNu (centerLayer o))).comp
        (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hF (q : Fin 3×ℤ) : F (single q 1)=nominalWeakColumn o n q := rfl
  have hlam0 (q : Fin 3×ℤ) (hq : chartLayout.index q=none) : tailSymbol (center o) n q.2≠0 :=
    fun h => tail_return_nonzero o n q hq (by simp [tailReturnSymbol,h])
  have chartLayout_head (j : Key) : chartLayout.head j=atKey j := rfl
  show ‖ContinuousLinearMap.id ℂ (FlatStage chartNu)-(flatReturn o n).comp F‖≤H+T
  rw [flatReturn,weakPreconditioner]
  refine BlockReturn.norm_defect_le _ _ chartLayout _ _ _ F (H+T) (add_nonneg hH hT)
    (fun j k => rawFieldMatrix o n k j) (fun j => offSource o (atKey j)) ?_ ?_
    (fun q => tailSymbol (center o) n q.2) (kernelColumn o) ?_ (fun q hq => inv_mul_cancel₀ (hlam0 q hq)) ?_
  · -- head column: the nominal head coordinates plus the off-head kernel
    intro j
    rw [chartLayout_head,hF]
    apply ext_toRealSeq
    funext q
    rw [toRealSeq_add,Pi.add_apply]
    cases hq : flatHead q with
    | none =>
      have hne : q≠atKey j := fun h => by rw [h,flatHead_atKey] at hq; exact Option.some_ne_none j hq
      rw [BlockReturn.toRealSeq_embed_tail _ chartLayout _ hq,zero_add,offSource_tail o _ q hq,
        nominal_column_split,toRealSeq_add,Pi.add_apply,toRealSeq_single,ite_eq_right hne,zero_add]
    | some i =>
      obtain rfl := atKey_flatHead hq
      rw [← chartLayout_head i,BlockReturn.toRealSeq_embed_head,chartLayout_head,offSource_head,add_zero,
        ←pullHead_coeff chartNu (weakWeight chartNu),nominal_head_column,matColumn_coeff]
  · -- head column: the exact integer head defect and the returned off-head kernel
    intro j
    have hd : ∑ i, ‖(if i=j then 1 else 0)-∑ k, M i k*N k j‖*flatWeight chartNu (chartLayout.head i)=
        ∑ i : Key, headWeight chartNu i*‖(1-M*N) i j‖ := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply]
      rfl
    have hO : ‖flatReturn o n (offSource o (atKey j))‖≤T*flatWeight chartNu (atKey j) := by
      rw [offSource_return]
      exact (near_column_cost o n (atKey j) ((atKey_supported j).trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _))
    refine (add_le_add (hd.le.trans (head_defect_operator o n (inverseMatrix o n) hSafe j)) hO).trans_eq ?_
    show H*flatWeight chartNu (atKey j)+T*flatWeight chartNu (atKey j)=(H+T)*flatWeight chartNu (atKey j)
    ring
  · -- tail column: the nominal diagonal plus the kernel
    intro q _
    rw [hF,nominal_column_split,single_smul (E := WeightedScalar ℂ (weakWeight chartNu)) q (tailSymbol (center o) n q.2)]
  · -- tail column: the returned kernel
    intro q hq
    have hq' : flatHead q=none := hq
    change ‖flatReturn o n (kernelColumn o q)‖≤_
    rw [tail_off_column o n q hq']
    exact (ho q).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH) (hw q))

open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget in
theorem decoded_candidate_injective (o : Label) (s : ℕ×ℚ) (hs : s∈sampleCaps o) :
    Function.Injective (candidateReturn o s.1) := by
  let a := inverseMatrix o s.1
  let c := center o
  let v := allColumnMasses a
  let h := headBound (headMasses a c s.1)
  let f := farBound c s.1
  let z := nearBound c v s.1
  let g := midBound v c
  let d := derivBound v c
  have hg : 0≤g := by
    dsimp [g,midBound]
    refine le_trans ?_ (le_max_right _ _)
    positivity
  have hd : 0≤d := by
    dsimp [d,derivBound]
    refine le_trans ?_ (le_max_right _ _)
    positivity
  have hρ : 0≤rho o := by cases o <;> norm_num [rho]
  have hgood := (all_sample_bounds o s hs).1
  have hle : h+max z f≤(assembledBound o s.1 a).1 := by
    change h+max z f≤h+max f z+rho o*(d+(s.1+2:ℕ)*g)
    have hz : 0≤((s.1+2:ℕ):ℚ) := Nat.cast_nonneg _
    have hs : 0≤rho o*(d+(s.1+2:ℕ)*g) := mul_nonneg hρ (add_nonneg hd (mul_nonneg hz hg))
    rw [max_comm z f]
    linarith
  have hlt : (h:ℝ)+max (z:ℝ) (f:ℝ)<1 := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr (hle.trans_lt hgood)
    simpa only [Rat.cast_add,Rat.cast_max,Rat.cast_one] using hq
  let F : FlatStage chartNu→L[ℂ]WeakStage chartNu :=
    (weakHomological chartNu (nominalOmega (center o)) (nominalEll (center o)) s.1
      (linearization chartNu (centerLayer o))).comp
        (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hδ : ‖ContinuousLinearMap.id ℂ (FlatStage chartNu)-(flatReturn o s.1).comp F‖<1 :=
    (nominal_defect_bound o s.1 (sample_digits_safe o s hs)).trans_lt hlt
  apply Function.Injective.comp (flatEquiv chartNu).symm.injective
  exact BlockReturn.blockCLM_injective_of_defect _ _ _ _ _ _ F hδ

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
