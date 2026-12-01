import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleColumns

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NearLoopSemantics

/-! The signed near convolution is charged term by term to the
returned head or returned tail. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

private theorem push_atom (v : PosReal) (j : Key) (c : ℂ) :
    pushHead v (single j c)=single (atKey j) c := by
  apply ext_toRealSeq
  funext p
  rw [pushHead_coeff,toRealSeq_single]
  cases h : flatHead p with
  | none =>
    have hp : p≠atKey j := by intro e;rw [e,flatHead_atKey] at h;contradiction
    simp [hp]
  | some k =>
    rw [←atKey_flatHead h]
    simp [toRealSeq_single,atKey_injective.eq_iff]

private theorem matrix_atom (v : PosReal) (a : Matrix Key Key ℂ) (j : Key) :
    matCLM v a (single j 1)=matColumn v a j := by
  apply ext_toRealSeq
  funext i
  simp [matCLM_rows,matColumn_coeff,Matrix.mulVec,dotProduct,toRealSeq_single]

theorem head_return_column (o : Label) (n : ℕ) (p : Fin 3×ℤ) (j : Key)
    (hp : flatHead p=some j) :
    ‖flatReturn o n (single p 1)‖≤(columnMass (inverseMatrix o n) j:ℝ)/((massGrid*qDen:ℕ):ℝ) := by
  rw [return_atom,hp]
  dsimp only
  rw [matrix_atom,matColumn,map_sum]
  let f : Key→FlatStage chartNu := fun i => pushHead chartNu
    (single i (rawInverseMatrix (inverseMatrix o n) i j))
  have h : ‖∑ i : Key, f i‖≤∑ i : Key,‖f i‖ := norm_sum_le Finset.univ f
  apply h.trans
  have hg : 0<qDen := by norm_num [qDen]
  have hq (i : Key) : (mode i.val).natAbs≤300 := (atKey_supported i).trans (by decide)
  calc
    _ ≤ ∑ i : Key, ((up (mode i.val)*exactCap (entryAt (inverseMatrix o n) i.val j.val):ℕ):ℝ)/
        ((massGrid*qDen:ℕ):ℝ) := by
      apply sum_le_sum
      intro i _
      simp only [f,push_atom,norm_single,WeightedScalar.fiberTrivialization_weight]
      change ‖(entryAt (inverseMatrix o n) i.val j.val:ℂ)/(qDen:ℂ)‖*nu (mode i.val)≤_
      rw [mul_comm]
      exact productWeight_bound (hq i) _ _ hg
    _ = _ := by rw [←sum_div,←Nat.cast_sum,columnMass]

theorem tail_return_column (o : Label) (n : ℕ) (p : Fin 3×ℤ)
    (hp : flatHead p=none) :
    ‖flatReturn o n (single p 1)‖≤
      (tailDivisorBound (center o) n:ℝ)*flatWeight chartNu p := by
  rw [return_atom,hp,norm_single,WeightedScalar.fiberTrivialization_weight]
  exact mul_le_mul_of_nonneg_right (tail_return_strong_symbol o n p hp)
    (pow_nonneg chartNu.coe_pos.le _)

def kernelValue (o : Label) (i j : Fin 3) (k : ℤ) : ℂ :=
  ((opNumerator (center o) i.val j.val k:GI):ℂ)/((3*scale:ℕ):ℂ)

def offTerm (o : Label) (n : ℕ) (p : Fin 3×ℤ) (i : Fin 3) (q : Width) : FlatStage chartNu :=
  let m := (q.val:ℤ)-100
  let t := (i,p.2+m)
  if 100<t.2.natAbs ∨ 100<p.2.natAbs then
    kernelValue o i p.1 m • flatReturn o n (single t 1)
  else 0

def offColumn (o : Label) (n : ℕ) (p : Fin 3×ℤ) : FlatStage chartNu :=
  ∑ q : Width, ∑ i : Fin 3,offTerm o n p i q

private theorem kernel_cost (o : Label) (i j : Fin 3) (k : ℤ) :
    ‖kernelValue o i j k‖≤(exactCap (opNumerator (center o) i.val j.val k):ℝ)/(3*scale:ℕ) := by
  rw [kernelValue,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (exactCap_sound _) (Nat.cast_nonneg _)

private theorem atHeadCharge {i : Fin 3} {m : ℤ} (hm : m.natAbs≤100) :
    ∃ j : Key, flatHead (i,m)=some j ∧ j.val=key i.val (m+100).toNat := by
  unfold flatHead
  simp only [hm,dite_eq_left]
  exact ⟨_,rfl,rfl⟩

private theorem asComplexBudget (o : Label) (n : ℕ) (p : Fin 3×ℤ) (i : Fin 3)
    (q : Width) (hk : p.2.natAbs≤200) :
    ‖offTerm o n p i q‖≤
      (((nearOutputTail (center o) p.1 p.2 i q:ℕ):ℝ)*
          (tailDivisorBound (center o) n:ℝ)+
        ((nearOutputHead (center o) (allColumnMasses (inverseMatrix o n)) p.1 p.2 i q:ℕ):ℝ)/qDen)/
        ((massGrid*(3*scale):ℕ):ℝ) := by
  have hq := q.isLt
  let m := (q.val:ℤ)-100
  let t : Fin 3×ℤ := (i,p.2+m)
  have ht : t.2.natAbs≤300 := by dsimp [t,m];omega
  have hTail : 0≤(tailDivisorBound (center o) n:ℝ) := by
    unfold tailDivisorBound
    push_cast
    positivity
  have hm : (0:ℝ)<massGrid := by norm_num [massGrid]
  have hs : 0<(3*scale:ℕ) := by norm_num [scale]
  have hqD : (0:ℝ)<qDen := by norm_num [qDen]
  have hs' : (0:ℝ)<(3*scale:ℕ) := by exact_mod_cast hs
  let cap := exactCap (opNumerator (center o) i.val p.1.val m)
  have hK : ‖kernelValue o i p.1 m‖≤(cap:ℝ)/(3*scale:ℕ) := kernel_cost o i p.1 m
  by_cases h : 100<t.2.natAbs
  · have he : flatHead t=none := by simp [flatHead,not_le.mpr h]
    have hterm : offTerm o n p i q=kernelValue o i p.1 m • flatReturn o n (single t 1) := by
      unfold offTerm
      dsimp only
      rw [ite_eq_left (show 100<(p.2+m).natAbs ∨ 100<p.2.natAbs from Or.inl h)]
    have hT : nearOutputTail (center o) p.1 p.2 i q = up t.2*cap := by
      unfold nearOutputTail
      dsimp only
      rw [ite_eq_left (show 100<(p.2+m).natAbs from h)]
    have hH : nearOutputHead (center o) (allColumnMasses (inverseMatrix o n)) p.1 p.2 i q=0 := by
      unfold nearOutputHead
      dsimp only
      rw [ite_eq_left (show 100<(p.2+m).natAbs from h)]
    have hw : flatWeight chartNu t≤(up t.2:ℝ)/massGrid := up_sound ht
    have hr := (tail_return_column o n t he).trans (mul_le_mul_of_nonneg_left hw hTail)
    rw [hterm,norm_smul,hT,hH]
    refine (mul_le_mul hK hr (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hs'.le)).trans_eq ?_
    push_cast
    ring
  · by_cases hp : 100<p.2.natAbs
    · obtain ⟨r,hR,hKey⟩:=atHeadCharge (i:=i) (m:=t.2) (not_lt.mp h)
      have hr' : flatHead t=some r := hR
      have hterm : offTerm o n p i q=kernelValue o i p.1 m • flatReturn o n (single t 1) := by
        unfold offTerm
        dsimp only
        rw [ite_eq_left (show 100<(p.2+m).natAbs ∨ 100<p.2.natAbs from Or.inr hp)]
      have hT : nearOutputTail (center o) p.1 p.2 i q=0 := by
        unfold nearOutputTail
        dsimp only
        rw [ite_eq_right (show ¬100<(p.2+m).natAbs from h)]
      have hH : nearOutputHead (center o) (allColumnMasses (inverseMatrix o n)) p.1 p.2 i q=
          columnMass (inverseMatrix o n) r*cap := by
        unfold nearOutputHead
        dsimp only
        rw [ite_eq_right (show ¬100<(p.2+m).natAbs from h),ite_eq_left hp]
        have he : r.val=key i.val (p.2+m+100).toNat := hKey
        rw [←he]
        exact congrArg (· * cap) (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup (columnMass (inverseMatrix o n)) r)
      rw [hterm,norm_smul,hT,hH]
      refine (mul_le_mul hK (head_return_column o n t r hr') (norm_nonneg _)
        (div_nonneg (Nat.cast_nonneg _) hs'.le)).trans_eq ?_
      push_cast
      ring
    · unfold offTerm nearOutputTail nearOutputHead
      dsimp only
      have hn : ¬100<(p.2+((q.val:ℤ)-100)).natAbs := h
      simp only [hn,hp,or_false,ite_false,norm_zero,
        Nat.cast_zero,zero_mul,zero_div,zero_add,le_refl]

theorem near_down_pos (k : ℤ) (h : k.natAbs≤200) : 0<down k := by
  have hs : ∀ k : Fin 401, 0<down ((k.val:ℤ)-200) := by native_decide
  let q : Fin 401 := ⟨(k+200).toNat,by omega⟩
  have hq : (q.val:ℤ)-200=k := by dsimp [q];omega
  simpa only [hq] using hs q

private theorem near_nonneg (o : Label) (n : ℕ) (j : Fin 3) (k : ℤ) :
    0≤nearClosed (center o) (allColumnMasses (inverseMatrix o n)) n j k := by
  unfold nearClosed tailDivisorBound
  positivity

theorem near_column_cost (o : Label) (n : ℕ) (p : Fin 3×ℤ)
    (hp : p.2.natAbs≤200) :
    ‖offColumn o n p‖≤
      (nearBound (center o) (allColumnMasses (inverseMatrix o n)) n:ℝ)*flatWeight chartNu p := by
  let C := nearClosed (center o) (allColumnMasses (inverseMatrix o n)) n p.1 p.2
  let U := nearBound (center o) (allColumnMasses (inverseMatrix o n)) n
  let v := center o
  let a := allColumnMasses (inverseMatrix o n)
  let D : ℝ := (massGrid*(3*scale):ℕ)
  let B : ℝ := tailDivisorBound v n
  let P (q : Width) (i : Fin 3) : ℝ := (nearOutputTail v p.1 p.2 i q:ℕ)
  let Q (q : Width) (i : Fin 3) : ℝ := (nearOutputHead v a p.1 p.2 i q:ℕ)
  have h₀ : ‖offColumn o n p‖ ≤ ∑ q : Width, ∑ i : Fin 3,(P q i*B+Q q i/qDen)/D := by
    unfold offColumn
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    exact asComplexBudget o n p i q hp
  have hh : (∑ q : Width, ∑ i : Fin 3,(P q i*B+Q q i/qDen)/D)=
      (C:ℝ) * ((down p.2:ℝ)/massGrid) := by
    have hD : (down p.2:ℝ)≠0 := by exact_mod_cast (near_down_pos p.2 hp).ne'
    simp only [←sum_div,←sum_mul,sum_add_distrib]
    dsimp [P,Q,B,C,D,v,a,nearClosed]
    push_cast
    field_simp [hD,show (massGrid:ℝ)≠0 by norm_num [massGrid],
      show (scale:ℝ)≠0 by norm_num [scale],show (qDen:ℝ)≠0 by norm_num [qDen]]
  rw [hh] at h₀
  have h₁ : (C:ℝ)≤(U:ℝ) := by exact_mod_cast nearClosed_at o n p.1 p.2 hp
  have h₂ : 0≤(U:ℝ) := (by exact_mod_cast near_nonneg o n p.1 p.2 : (0:ℝ)≤(C:ℝ)).trans h₁
  exact h₀.trans (mul_le_mul h₁ (down_sound (hp.trans (by decide))) (by positivity) h₂)

private theorem finite_weight_multiplicative (p : Fin 3×ℤ) (i : Fin 3) (q : Width) :
    flatWeight chartNu (i,p.2+((q.val:ℤ)-100))≤
      flatWeight chartNu p*nu ((q.val:ℤ)-100) := by
  change (chartNu:ℝ)^(p.2+((q.val:ℤ)-100)).natAbs ≤
    (chartNu:ℝ)^p.2.natAbs*(chartNu:ℝ)^((q.val:ℤ)-100).natAbs
  rw [←pow_add]
  exact pow_le_pow_right₀ chartNu_ge.out (Int.natAbs_add_le _ _)

private theorem max_row_mass (o : Label) (j : Fin 3) :
    (compMass (center o) j:ℝ)/(3*massGrid*scale:ℕ)≤(centerMass (center o):ℝ) := by
  have h (o : Label) : ∀ j : Fin 3,
      (compMass (center o) j:ℚ)/(3*massGrid*scale:ℕ)≤centerMass (center o) := by
    cases o <;> native_decide
  let q : ℚ := (compMass (center o) j:ℚ)/(3*massGrid*scale:ℕ)
  have hh : (q:ℝ)≤(centerMass (center o):ℝ) := Rat.cast_le.mpr (h o j)
  simpa only [q,Rat.cast_div,Rat.cast_natCast] using hh

theorem far_column_cost (o : Label) (n : ℕ) (p : Fin 3×ℤ) (hp : 200<p.2.natAbs) :
    ‖offColumn o n p‖≤(farBound (center o) n:ℝ)*flatWeight chartNu p := by
  let v := center o
  let b : ℝ := tailDivisorBound v n
  have hb : 0≤b := by dsimp [b,tailDivisorBound];push_cast;positivity
  let C (q : Width) (i : Fin 3) : ℝ :=
    ((up ((q.val:ℤ)-100)*exactCap (opNumerator v i.val p.1.val ((q.val:ℤ)-100)):ℕ):ℝ)/
      ((massGrid*(3*scale):ℕ):ℝ)*b*flatWeight chartNu p
  have hTerm (q : Width) (i : Fin 3) : ‖offTerm o n p i q‖≤C q i := by
    have hQ := q.isLt
    let m := (q.val:ℤ)-100
    let t := (i,p.2+m)
    have h : 100<t.2.natAbs := by dsimp [t,m];omega
    have hN : flatHead t=none := by simp [flatHead,not_le.mpr h]
    have hterm : offTerm o n p i q=kernelValue o i p.1 m • flatReturn o n (single t 1) := by
      unfold offTerm
      dsimp only
      rw [ite_eq_left (show 100<(p.2+m).natAbs ∨ 100<p.2.natAbs from Or.inr (by omega))]
    rw [hterm,norm_smul]
    have hr := tail_return_column o n t hN
    have H := (hr.trans (mul_le_mul_of_nonneg_left (finite_weight_multiplicative p i q) hb))
    have K : ‖kernelValue o i p.1 m‖*nu m ≤
      ((up m*exactCap (opNumerator v i.val p.1.val m):ℕ):ℝ)/((massGrid*(3*scale):ℕ):ℝ) := by
      rw [mul_comm]
      exact productWeight_bound (by dsimp [m];omega) _ _ (by norm_num [scale])
    calc
      _ ≤ ‖kernelValue o i p.1 m‖*(b*(flatWeight chartNu p*nu m)) :=
        mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _ = (‖kernelValue o i p.1 m‖*nu m)*b*flatWeight chartNu p := by ring
      _ ≤ C q i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right K hb)
        (pow_nonneg chartNu.coe_pos.le _)
  have H : ‖offColumn o n p‖≤∑ q : Width, ∑ i : Fin 3,C q i := by
    unfold offColumn
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q _
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun i _=>hTerm q i
  apply H.trans
  simp only [C,←sum_mul,←sum_div,←Nat.cast_sum]
  have h := max_row_mass o p.1
  unfold compMass at h
  have he : (massGrid*(3*scale):ℕ)=3*massGrid*scale := by ring
  rw [he]
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hb)
    (show 0≤flatWeight chartNu p from pow_nonneg chartNu.coe_pos.le _)
  simpa only [farBound,Rat.cast_mul,v,b] using H

/-- The strong norm of the nominal cycle linearization is controlled
by the same per-component signed masses used in the far bound. -/
theorem nominal_field_norm (o : Label) :
    ‖linearization chartNu (centerLayer o)‖ ≤ (centerMass (center o):ℝ) := by
  have hm : 0≤(centerMass (center o):ℝ) :=
    (by positivity : (0:ℝ)≤(compMass (center o) 0:ℝ)/(3*massGrid*scale:ℕ)).trans (max_row_mass o 0)
  apply linearization_norm_le chartNu _ _ hm
  intro j
  apply le_trans _ (max_row_mass o j)
  have h (i : Fin 3) :
      linearizationMatrix chartNu (centerLayer o) i j =
      ∑ q : Width, single ((q.val:ℤ)-100) (-kernelValue o i j ((q.val:ℤ)-100)) := by
    apply ext_toRealSeq
    funext k
    rw [toRealSeq_finset_sum]
    by_cases hk : k.natAbs≤100
    · let u : Width := ⟨(k+100).toNat,by omega⟩
      have hu : (u.val:ℤ)-100=k := by dsimp [u];omega
      rw [←hu]
      have hKey (q : Width) : ((u.val:ℤ)-100=(q.val:ℤ)-100) ↔ u=q := by
        constructor
        · intro he
          exact Fin.ext (by omega)
        · rintro rfl
          rfl
      simp only [toRealSeq_single,hKey,sum_ite_eq,mem_univ,ite_true]
      rw [kernelValue]
      push_cast
      have hr := opNumerator_rows o i j ((u.val:ℤ)-100)
      linear_combination -hr
    · rw [matrix_entry_far _ _ _ _ (lt_of_not_ge hk)]
      symm
      apply sum_eq_zero
      intro q _
      have hq := q.isLt
      have hn : k≠(q.val:ℤ)-100 := by omega
      simp [toRealSeq_single,hn]
  simp_rw [h]
  have hp : 0<(3*scale:ℕ) := by norm_num [scale]
  calc
    _ ≤ ∑ i : Fin 3,∑ q : Width,
        ((up ((q.val:ℤ)-100)*exactCap (opNumerator (center o) i.val j.val ((q.val:ℤ)-100)):ℕ):ℝ) /
          ((massGrid*(3*scale):ℕ):ℝ) := by
      apply sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (sum_le_sum fun q _=>?_ )
      rw [norm_single,geomFiberZ_weight,norm_neg,mul_comm]
      have hq:=q.isLt
      exact productWeight_bound (by omega) _ _ hp
    _ = _ := by
      rw [sum_comm]
      simp only [compMass,←sum_div,←Nat.cast_sum]
      rw [show (massGrid*(3*scale):ℕ)=3*massGrid*scale by ring]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
