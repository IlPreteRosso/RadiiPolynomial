import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleColumnCosts

/-! Nominal Jacobian columns in the weak Fourier row space.
The only infinite operation is the already bounded derivative. -/
noncomputable section
set_option maxRecDepth 8192
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness

def nominalWeakColumn (o : Label) (n : ℕ) (p : Fin 3×ℤ) : WeakStage chartNu :=
  weakHomological chartNu (nominalOmega (center o)) (nominalEll (center o)) n
    (linearization chartNu (centerLayer o)) ((flatEquiv chartNu).symm (single p 1))

private theorem kernel_as_field (o : Label) (i j : Fin 3) (k : ℤ) :
    kernelValue o i j k=-toRealSeq (linearizationMatrix chartNu (centerLayer o) i j) k := by
  rw [opNumerator_rows]
  simp [kernelValue,Nat.cast_mul]

private theorem layer_of_flat_atom (ν : PosReal) (p : Fin 3×ℤ) (j : Fin 3) :
    (flatEquiv ν).symm (single p 1) j =
      if j=p.1 then single p.2 1 else 0 := by
  apply ext_toRealSeq
  funext k
  change coeff ((flatEquiv ν).symm (single p 1)) j k=_
  rw [flatEquiv_symm_coeff,toRealSeq_single]
  rcases p with ⟨i,l⟩
  by_cases h : j=i
  · simp [h,toRealSeq_single,Prod.mk.injEq]
  · simp [h,toRealSeq_zero,Prod.mk.injEq]

private theorem linearization_flat_atom (o : Label) (p q : Fin 3×ℤ) :
    coeff ((linearization chartNu (centerLayer o)) ((flatEquiv chartNu).symm (single p 1))) q.1 q.2 =
      toRealSeq (linearizationMatrix chartNu (centerLayer o) q.1 p.1) (q.2-p.2) := by
  rw [coeff,linearization_apply]
  simp_rw [layer_of_flat_atom]
  rw [show (∑ i : Fin 3, linearizationMatrix chartNu (centerLayer o) q.1 i *
      (if i=p.1 then single p.2 1 else 0)) =
      linearizationMatrix chartNu (centerLayer o) q.1 p.1 * single p.2 1 from by
        simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]]
  rw [toRealSeq_mul_single,mul_one]

theorem nominal_column_coeff (o : Label) (n : ℕ) (p q : Fin 3×ℤ) :
    toRealSeq (nominalWeakColumn o n p) q =
      (if q=p then tailSymbol (center o) n p.2 else 0)+kernelValue o q.1 p.1 (q.2-p.2) := by
  rcases q with ⟨i,k⟩
  have he := linearization_flat_atom o p (i,k)
  dsimp only [Prod.fst,Prod.snd] at he
  rw [nominalWeakColumn,weakHomological_coeff,flatEquiv_symm_coeff,toRealSeq_single,
    he,kernel_as_field,nominal_den_eq,sub_eq_add_neg]
  by_cases h : (i,k)=p
  · subst p
    simp
  · simp [h]

def kernelColumn (o : Label) (p : Fin 3×ℤ) : WeakStage chartNu :=
  ∑ l : Width, ∑ i : Fin 3,
    single (i,p.2+((l.val:ℤ)-100)) (kernelValue o i p.1 ((l.val:ℤ)-100))

theorem kernelColumn_coeff (o : Label) (p q : Fin 3×ℤ) :
    toRealSeq (kernelColumn o p) q=kernelValue o q.1 p.1 (q.2-p.2) := by
  classical
  have hEq (i : Fin 3) (l : ℤ) : q=(i,l) ↔ q.1=i ∧ q.2=l := by
    rcases q with ⟨j,k⟩
    simp only [Prod.mk.injEq]
  simp only [kernelColumn,toRealSeq_finset_sum,toRealSeq_single,hEq]
  have hh (l : Width) :
      (∑ i : Fin 3, if q.1=i ∧ q.2=p.2+((l.val:ℤ)-100) then
        kernelValue o i p.1 ((l.val:ℤ)-100) else 0)=
      if q.2-p.2=(l.val:ℤ)-100 then kernelValue o q.1 p.1 ((l.val:ℤ)-100) else 0 := by
    by_cases h : q.2-p.2=(l.val:ℤ)-100
    · have he : q.2=p.2+((l.val:ℤ)-100) := by omega
      simp [he]
    · have he : q.2≠p.2+((l.val:ℤ)-100) := by omega
      simp [h,he]
  simp_rw [hh]
  by_cases h : (q.2-p.2).natAbs≤100
  · let v : Width := ⟨(q.2-p.2+100).toNat,by omega⟩
    have he : q.2-p.2=(v.val:ℤ)-100 := by dsimp [v];omega
    have heq (l : Width) : (q.2-p.2=(l.val:ℤ)-100) ↔ v=l := by
      rw [he]
      constructor
      · intro h
        exact Fin.ext (by omega)
      · intro h
        rw [h]
    simp_rw [heq]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [he]
  · have h0 (l : Width) : ¬q.2-p.2=(l.val:ℤ)-100 := by
      have hl := l.isLt
      omega
    simp only [h0,ite_false,Finset.sum_const_zero,kernelValue]
    rw [opNumerator_far o q.1 p.1 _ (lt_of_not_ge h),map_zero,zero_div]

theorem nominal_column_split (o : Label) (n : ℕ) (p : Fin 3×ℤ) :
    nominalWeakColumn o n p=
      single p (tailSymbol (center o) n p.2)+kernelColumn o p := by
  apply ext_toRealSeq
  funext q
  rw [nominal_column_coeff,toRealSeq_add,Pi.add_apply,toRealSeq_single,kernelColumn_coeff]

theorem nominal_head_column (o : Label) (n : ℕ) (j : Key) :
    pullHead chartNu (weakWeight chartNu) (nominalWeakColumn o n (atKey j))=
      matColumn chartNu (rawFieldMatrix o n) j := by
  apply ext_toRealSeq
  funext i
  rw [pullHead_coeff,nominal_column_coeff,matColumn_coeff,rawFieldMatrix,decodeMatrix,
    nominalNumerators,map_add,add_div]
  simp only [atKey_injective.eq_iff]
  have he :
      ((nominalDiagonal o n j:GI):ℂ)/((3*scale:ℕ):ℂ)=tailSymbol (center o) n (atKey j).2 := by
    have hs : (scale:ℝ)≠0 := by norm_num [scale]
    apply Complex.ext
    · rw [nominalDiagonal,Complex.div_natCast_re,GaussianInt.re_toComplex]
      simp [tailSymbol,atKey,Int.cast_mul,Nat.cast_mul]; field_simp [hs]
    · rw [nominalDiagonal,Complex.div_natCast_im,GaussianInt.im_toComplex]
      simp [tailSymbol,atKey,Int.cast_mul,Nat.cast_mul]; field_simp [hs]

  by_cases h : i=j
  · subst j
    simp [nominalKernel,kernelValue,atKey,add_comm];
      simpa only [atKey,Nat.cast_mul,Nat.cast_ofNat] using he.symm
  · simp [nominalKernel,kernelValue,atKey,h,add_comm]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
