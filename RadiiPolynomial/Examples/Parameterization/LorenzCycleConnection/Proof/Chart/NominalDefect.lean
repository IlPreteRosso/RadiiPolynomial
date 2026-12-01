import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NominalColumns

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleDerivativeBounds

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleInjection

/-! The nominal full-space defect is the finite inverse defect
and the signed off-head kernel. The nominal diagonal cancels
pointwise on the infinite tail. -/
noncomputable section
set_option maxRecDepth 8192
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

private theorem head_push_norm (ν : PosReal) (x : FiniteLayer ν) :
    ‖pushHead ν x‖≤‖x‖ := by
  have hb (j : Key) : ‖(single (atKey j) 1:FlatStage ν)‖≤
      1*FiberTrivialization.weight (E:=WeightedScalar ℂ (headWeight ν)) j := by
    rw [norm_single,WeightedScalar.fiberTrivialization_weight,WeightedScalar.fiberTrivialization_weight,
      norm_one,one_mul,one_mul]
    rfl
  let T : FiniteLayer ν→L[ℂ] FlatStage ν := liftCLM (fun j=>single (atKey j) 1) 1 hb
  have h : pushHead ν=T := by
    apply continuousLinearMap_ext
    intro j
    rw [show T (single j 1)=single (atKey j) 1 by dsimp [T]; rw [liftCLM_single,one_smul]]
    apply ext_toRealSeq
    funext p
    rw [pushHead_coeff,toRealSeq_single]
    cases he : flatHead p with
    | none =>
      have hn : p≠atKey j := by intro h;rw [h,flatHead_atKey] at he;contradiction
      simp [hn]
    | some i =>
      rw [←atKey_flatHead he]
      simp [toRealSeq_single,atKey_injective.eq_iff]
  rw [h]
  simpa only [one_mul] using norm_liftCLM_apply_le _ _ hb x

private theorem returned_tail_atom (o : Label) (n : ℕ) (p : Fin 3×ℤ) (z : ℂ) :
    returnedTail chartNu (tailReturnSymbol o n) _
        (tail_return_weak_column o n) (single p z) =
      z • diagonalAtom chartNu (tailReturnSymbol o n) p := by
  rw [returnedTail,liftCLM_single]

private theorem return_scaled (o : Label) (n : ℕ) (p : Fin 3×ℤ) (z : ℂ) :
    flatReturn o n (single p z)=z • flatReturn o n (single p 1) := by
  have h : (single p z:WeakStage chartNu)=z • single p 1 := by
    apply ext_toRealSeq
    funext q
    rw [toRealSeq_single,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,toRealSeq_single]
    by_cases h : q=p <;> simp [h]
  rw [h,map_smul]

private theorem tail_on_head (o : Label) (n : ℕ) (p : Fin 3×ℤ) (j : Key)
    (hp : flatHead p=some j) :
    returnedTail chartNu (tailReturnSymbol o n) _
        (tail_return_weak_column o n) (nominalWeakColumn o n p) =
      offColumn o n p := by
  rw [nominal_column_split,map_add,returned_tail_atom,diagonalAtom,
    ite_eq_right (by simp [hp]),single_smul,zero_smul,smul_zero,zero_add]
  have hP : p.2.natAbs≤100 := atKey_flatHead hp ▸ atKey_supported j
  simp only [kernelColumn,offColumn,map_sum,returned_tail_atom]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro i _
  let m : ℤ := (q.val:ℤ)-100
  let t : Fin 3×ℤ := (i,p.2+m)
  by_cases h : 100<t.2.natAbs
  · have ht : flatHead t=none := by simp [flatHead,not_le.mpr h]
    rw [offTerm,ite_eq_left (show 100<t.2.natAbs ∨ _ from Or.inl h),return_atom,ht,diagonalAtom,ite_eq_left ht]
  · obtain ⟨s,hs⟩ : ∃ j : Key, flatHead t=some j := by
      unfold flatHead
      simp only [dite_eq_left (not_lt.mp h)]
      exact ⟨_,rfl⟩
    have hn : ¬flatHead t=none := by rw [hs];simp
    have hNo : ¬(100<t.2.natAbs ∨ 100<p.2.natAbs) := not_or.mpr ⟨h,not_lt.mpr hP⟩
    rw [offTerm,ite_eq_right hNo,diagonalAtom,ite_eq_right hn,single_smul,zero_smul,smul_zero]

theorem returned_nominal_tail_column (o : Label) (n : ℕ) (p : Fin 3×ℤ) (hp : flatHead p=none) :
    flatReturn o n (nominalWeakColumn o n p)=single p 1+offColumn o n p := by
  have hK : 100<p.2.natAbs := by by_contra h; simp [flatHead,not_lt.mp h] at hp
  rw [nominal_column_split,map_add,return_scaled,return_atom,hp,tailReturnSymbol]
  have hNZ : tailSymbol (center o) n p.2≠0 := by
    intro h
    have h0 := tail_return_nonzero o n p hp
    exact h0 (by simp [tailReturnSymbol,h])
  have he :
      tailSymbol (center o) n p.2 •
        (single p (tailSymbol (center o) n p.2)⁻¹:FlatStage chartNu)=single p 1 := by
    apply ext_toRealSeq
    funext q
    rw [toRealSeq_smul,Pi.smul_apply,smul_eq_mul,toRealSeq_single,toRealSeq_single]
    by_cases h : q=p <;> simp [h,hNZ]
  rw [he]
  congr 1
  simp only [kernelColumn,offColumn,map_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro i _
  rw [offTerm,ite_eq_left (Or.inr hK),return_scaled]

theorem returned_nominal_head_column (o : Label) (n : ℕ) (j : Key) :
    flatReturn o n (nominalWeakColumn o n (atKey j)) =
        pushHead chartNu (matCLM chartNu (rawInverseMatrix (inverseMatrix o n))
          (matColumn chartNu (rawFieldMatrix o n) j)) +
        offColumn o n (atKey j) := by
  rw [flatReturn,weakPreconditioner,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,nominal_head_column,tail_on_head o n _ j (flatHead_atKey j)]

def nominalDefect (o : Label) (n : ℕ) : FlatStage chartNu→L[ℂ]FlatStage chartNu :=
  1-(flatReturn o n).comp
      ((weakHomological chartNu (nominalOmega (center o)) (nominalEll (center o)) n
        (linearization chartNu (centerLayer o))).comp
          (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem exact_mat_atom (ν : PosReal) (M : Matrix Key Key ℂ) (j : Key) :
    matCLM ν M (single j 1)=matColumn ν M j := by
  apply ext_toRealSeq
  funext i
  simp [matCLM_rows,matColumn_coeff,Matrix.mulVec,dotProduct,toRealSeq_single]

private theorem pushed_unit (ν : PosReal) (j : Key) :
    (single (atKey j) 1:FlatStage ν)=pushHead ν (single j 1) := by
  apply ext_toRealSeq
  funext p
  rw [toRealSeq_single,pushHead_coeff]
  cases h : flatHead p with
  | none =>
    have hn : p≠atKey j := by intro h'; rw [h',flatHead_atKey] at h;contradiction
    simp [hn]
  | some k =>
    rw [←atKey_flatHead h]
    simp [atKey_injective.eq_iff,toRealSeq_single]

private def finiteDefect (o : Label) (n : ℕ) : Matrix Key Key ℂ :=
  1-rawInverseMatrix (inverseMatrix o n)*rawFieldMatrix o n

private theorem nominalDefect_on_atom (o : Label) (n : ℕ) (p : Fin 3×ℤ) :
    nominalDefect o n (single p 1)=single p 1-flatReturn o n (nominalWeakColumn o n p) := by
  simp only [nominalDefect,_root_.sub_apply,ContinuousLinearMap.comp_apply,nominalWeakColumn,
    one_apply_eq_self,ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv]

private theorem nominalDefect_tail (o : Label) (n : ℕ) (p : Fin 3×ℤ) (hp : flatHead p=none) :
    nominalDefect o n (single p 1)=-offColumn o n p := by
  rw [nominalDefect_on_atom,returned_nominal_tail_column o n p hp,
    sub_add_eq_sub_sub,sub_self,zero_sub]

private theorem nominalDefect_head (o : Label) (n : ℕ) (j : Key) :
    nominalDefect o n (single (atKey j) 1) =
      pushHead chartNu (matCLM chartNu (finiteDefect o n) (single j 1))-offColumn o n (atKey j) := by
  rw [nominalDefect_on_atom,returned_nominal_head_column,pushed_unit,sub_add_eq_sub_sub,←map_sub]
  simp only [finiteDefect,matCLM_sub,matCLM_id,matCLM_mul,_root_.sub_apply,
    ContinuousLinearMap.comp_apply,exact_mat_atom]
  rfl

private theorem head_weighted_action (ν : PosReal) (D : Matrix Key Key ℂ) (C : ℝ)
    (hD : ‖matCLM ν D‖≤C) (j : Key) :
    ‖pushHead ν (matCLM ν D (single j 1))‖≤C*flatWeight ν (atKey j) := by
  refine (head_push_norm _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_eq ?_))
  congr 1
  rw [norm_single,WeightedScalar.fiberTrivialization_weight,norm_one,one_mul]
  rfl

theorem nominal_defect_bound (o : Label) (n : ℕ)
    (hSafe : ∀ i : Key, ∀ j : Fin 3, safe (GProduct (inverseMatrix o n) (center o) i.val j.val)) :
    ‖nominalDefect o n‖≤(headBound (headMasses (inverseMatrix o n) (center o) n):ℝ)+
       max (nearBound (center o) (allColumnMasses (inverseMatrix o n)) n:ℝ) (farBound (center o) n:ℝ) := by
  let H := (headBound (headMasses (inverseMatrix o n) (center o) n):ℝ)
  let T := max (nearBound (center o) (allColumnMasses (inverseMatrix o n)) n:ℝ) (farBound (center o) n:ℝ)
  have hH : 0≤H := Rat.cast_nonneg.mpr (headBound_nonneg (headMasses (inverseMatrix o n) (center o) n))
  have hf : (0:ℝ)≤(farBound (center o) n:ℝ) := Rat.cast_nonneg.mpr (archive_far_nonneg o n)
  have hT : 0≤T := hf.trans (le_max_right _ _)
  have hh : ‖matCLM chartNu (finiteDefect o n)‖≤H :=
    matCLM_norm_le chartNu (finiteDefect o n) H hH (head_defect_operator o n _ hSafe)
  apply flat_norm_of_columns chartNu (nominalDefect o n) (H+T) (add_nonneg hH hT)
  intro p
  have hw : 0≤flatWeight chartNu p := pow_nonneg chartNu.coe_pos.le _
  have ho : ‖offColumn o n p‖≤T*flatWeight chartNu p := by
    by_cases h : p.2.natAbs≤200
    · exact (near_column_cost o n p h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
    · exact (far_column_cost o n p (lt_of_not_ge h)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
  cases hp : flatHead p with
  | none =>
    rw [nominalDefect_tail _ _ _ hp,norm_neg]
    exact ho.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH) hw)
  | some j =>
    have he := atKey_flatHead hp
    subst p
    rw [nominalDefect_head]
    have hc := head_weighted_action chartNu (finiteDefect o n) H hh j
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hc ho)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
