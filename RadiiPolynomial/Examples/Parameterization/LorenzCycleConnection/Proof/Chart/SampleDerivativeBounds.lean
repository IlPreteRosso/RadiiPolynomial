import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleColumnCosts

/-! Nominal forcing and derivative columns use the same archived
operator. The returned Euler factor is charged at the input mode. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

private theorem embed_single (ν : PosReal) (p : Fin 3×ℤ) :
    embedWeak ν (single p 1)=single p 1 := by
  rw [embedWeak,liftCLM_single,one_smul]

private theorem euler_single (ν : PosReal) (p : Fin 3×ℤ) :
    weakEuler ν (single p 1)=(Complex.I*(p.2:ℂ)) • (single p 1) := by
  apply ext_toRealSeq
  funext q
  rw [weakEuler_coeff,toRealSeq_single,toRealSeq_smul,Pi.smul_apply,smul_eq_mul,toRealSeq_single]
  by_cases h : q=p
  · subst q
    simp
  · simp [h]

private theorem rat_max_cost (a : Array ℕ) (s : Key→ℕ) (j : Key) :
    ((a[j.val]!*s j:ℕ):ℚ)/(qDen*down (mode j.val):ℕ) ≤ maxRatio a s := by
  let Q : ℚ := ((a[j.val]!*s j:ℕ):ℚ)/(qDen*down (mode j.val):ℕ)
  have H (x : List ℚ) (b : ℚ) (hb : Q≤b ∨ Q∈x) : Q≤x.foldl max b := by
    induction x generalizing b with
    | nil => simpa using hb
    | cons a l ih =>
      apply ih
      rcases hb with h | h
      · exact Or.inl (h.trans (le_max_left _ _))
      · rcases List.mem_cons.mp h with rfl | hl
        · exact Or.inl (le_max_right _ _)
        · exact Or.inr hl
  apply H _ 0
  exact Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩)

private theorem head_norm_with_factor (o : Label) (n : ℕ) (p : Fin 3×ℤ) (j : Key)
    (hp : flatHead p=some j) (s : Key→ℕ) :
    (s j:ℝ)*‖flatReturn o n (single p 1)‖ ≤
      (maxRatio (allColumnMasses (inverseMatrix o n)) s:ℝ)*flatWeight chartNu p := by
  let cs := allColumnMasses (inverseMatrix o n)
  have hx : cs[j.val]! = columnMass (inverseMatrix o n) j :=
    RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup (columnMass (inverseMatrix o n)) j
  have hn : (0:ℝ)<down (mode j.val) := by
    exact_mod_cast near_down_pos (mode j.val) ((atKey_supported j).trans (by decide))
  have hk : p.2=mode j.val := (congrArg Prod.snd (atKey_flatHead hp)).symm
  have hr := mul_le_mul_of_nonneg_left (head_return_column o n p j hp) (Nat.cast_nonneg (s j))
  rw [←hx] at hr
  let z : ℚ := ((cs[j.val]!*s j:ℕ):ℚ)/(qDen*down (mode j.val):ℕ)
  have hQ : (z:ℝ)≤(maxRatio cs s:ℝ) := Rat.cast_le.mpr (rat_max_cost cs s j)
  have hQ0 : 0≤(z:ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have he :
      (s j:ℝ) * (cs[j.val]!:ℝ)/((massGrid*qDen:ℕ):ℝ) =
      (z:ℝ)*((down (mode j.val):ℝ)/massGrid) := by
    have key : ∀ a c q d m : ℝ, q≠0 → d≠0 → m≠0 → a*c/(m*q)=c*a/(q*d)*(d/m) := by
      intro a c q d m hq hd hm
      field_simp
    dsimp [z]
    push_cast
    exact key _ _ _ _ _ (by norm_num [qDen]) hn.ne' (by norm_num [massGrid])
  rw [←mul_div_assoc,he] at hr
  refine hr.trans (mul_le_mul hQ ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hQ0.trans hQ))
  change (down (mode j.val):ℝ)/massGrid≤nu p.2
  rw [hk]
  exact down_sound ((atKey_supported j).trans (by decide))

private theorem headMode_natAbs (p : Fin 3×ℤ) (j : Key)
    (h : flatHead p=some j) : (mode j.val).natAbs=p.2.natAbs := by
  exact congrArg (fun q : Fin 3×ℤ=>q.2.natAbs) (atKey_flatHead h)

private theorem positive_omega (o : Label) : (0:ℝ)<frequency (center o) := by
  have h := (tables_checked o).2.2.1
  have hp : (0:ℤ)<frequency (center o) := (by norm_num [scale] : (0:ℤ)<2*(scale:ℤ)).trans h
  exact_mod_cast hp

private theorem norm_tail_raw (o : Label) (n : ℕ) (p : Fin 3×ℤ) (hp : flatHead p=none) :
    ‖flatReturn o n (single p 1)‖≤(scale:ℝ)/(frequency (center o):ℝ)*
        (flatWeight chartNu p/(p.2.natAbs:ℝ)) := by
  have hk : 100<p.2.natAbs := by by_contra h; simp [flatHead,not_lt.mp h] at hp
  have hReal : (p.2.natAbs:ℝ)=|(p.2:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have h1 : (1:ℝ)≤p.2.natAbs := by exact_mod_cast hk.le.trans' (by decide : 1≤100)
  have hc := tail_return_weak_column o n p
  rw [diagonalAtom,ite_eq_left hp,weakWeight,degree,←hReal,max_eq_right h1] at hc
  simpa only [return_atom,hp] using hc

private theorem flat_mid_cap (o : Label) (n : ℕ) :
    ‖(flatReturn o n).comp (embedWeak chartNu)‖≤
      (midBound (allColumnMasses (inverseMatrix o n)) (center o):ℝ) := by
  let N := (midBound (allColumnMasses (inverseMatrix o n)) (center o):ℝ)
  have hω := positive_omega o
  have hLow : (scale:ℝ)/((frequency (center o)).natAbs*101:ℕ)≤N := by
    dsimp [N,midBound]
    push_cast
    exact le_max_right _ _
  have hA : (0:ℝ)≤N := (show (0:ℝ)≤(scale:ℝ)/((frequency (center o)).natAbs*101:ℕ) by positivity).trans hLow
  apply flat_norm_of_columns _ _ N hA
  intro p
  rw [ContinuousLinearMap.comp_apply,embed_single]
  have hw : 0≤flatWeight chartNu p := pow_nonneg chartNu.coe_pos.le _
  cases hp : flatHead p with
  | some j =>
    have hC := head_norm_with_factor o n p j hp (fun _=>1)
    simp only [Nat.cast_one,one_mul] at hC
    exact hC.trans (mul_le_mul_of_nonneg_right (by dsimp [N,midBound];push_cast;exact le_max_left _ _) hw)
  | none =>
    have hk : 100<p.2.natAbs := by by_contra h; simp [flatHead,not_lt.mp h] at hp
    have hK : (101:ℝ)≤p.2.natAbs := by exact_mod_cast (show 101≤p.2.natAbs from hk)
    have hRn := norm_tail_raw o n p hp
    have hPos : ((frequency (center o)).natAbs:ℝ)=(frequency (center o):ℝ) := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (by exact_mod_cast hω)]
    apply hRn.trans
    have hLe := div_le_div_of_nonneg_left hw (by norm_num : (0:ℝ)<101) hK
    refine (mul_le_mul_of_nonneg_left hLe (div_nonneg (Nat.cast_nonneg _) hω.le)).trans ?_
    rw [show (scale:ℝ)/((frequency (center o)):ℝ)*(flatWeight chartNu p/101) =
      ((scale:ℝ)/((frequency (center o)).natAbs*101:ℕ))*flatWeight chartNu p by push_cast;rw [hPos];ring]
    exact mul_le_mul_of_nonneg_right hLow hw

private theorem flat_euler_cap (o : Label) (n : ℕ) :
    ‖(flatReturn o n).comp (weakEuler chartNu)‖≤
      (derivBound (allColumnMasses (inverseMatrix o n)) (center o):ℝ) := by
  let N := (derivBound (allColumnMasses (inverseMatrix o n)) (center o):ℝ)
  have hω := positive_omega o
  have hLow : (scale:ℝ)/(frequency (center o):ℝ)≤N := by
    have hPos : ((frequency (center o)).natAbs:ℝ)=(frequency (center o):ℝ) := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (by exact_mod_cast hω)]
    dsimp only [N,derivBound]
    push_cast
    rw [hPos]
    exact le_max_right _ _
  have hA : (0:ℝ)≤N := (div_nonneg (Nat.cast_nonneg _) hω.le).trans hLow
  apply flat_norm_of_columns _ _ N hA
  intro p
  rw [ContinuousLinearMap.comp_apply,euler_single,map_smul,norm_smul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_intCast]
  have hw : 0≤flatWeight chartNu p := pow_nonneg chartNu.coe_pos.le _
  cases hp : flatHead p with
  | some j =>
    have h := head_norm_with_factor o n p j hp (fun k=>(mode k.val).natAbs)
    have hR : |(p.2:ℝ)|=(p.2.natAbs:ℝ) := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [headMode_natAbs _ _ hp] at h
    rw [hR]
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [N,derivBound];push_cast;exact le_max_left _ _) hw)
  | none =>
    have hk : 100<p.2.natAbs := by by_contra h; simp [flatHead,not_lt.mp h] at hp
    have hd : (0:ℝ)<p.2.natAbs := by exact_mod_cast (show 0<p.2.natAbs by omega)
    have hR : |(p.2:ℝ)|=(p.2.natAbs:ℝ) := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [hR]
    have hr := mul_le_mul_of_nonneg_left (norm_tail_raw o n p hp) hd.le
    have he : (p.2.natAbs:ℝ) * ((scale:ℝ)/(frequency (center o):ℝ) *
        (flatWeight chartNu p/(p.2.natAbs:ℝ))) =
        ((scale:ℝ)/(frequency (center o):ℝ))*flatWeight chartNu p := by
      field_simp [hd.ne']
    rw [he] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right hLow hw)

private def transportFlat (T : FlatStage chartNu→L[ℂ]FlatStage chartNu) : Stage chartNu→L[ℂ]Stage chartNu :=
  (flatEquiv chartNu).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (flatEquiv chartNu).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem transportFlat_bound
    (T : FlatStage chartNu→L[ℂ]FlatStage chartNu) (C : ℝ) (h : ‖T‖≤C) :
    ‖transportFlat T‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg T).trans h)
  intro x
  change ‖(flatEquiv chartNu).symm (T ((flatEquiv chartNu) x))‖≤C*‖x‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((ContinuousLinearMap.le_opNorm T _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem candidate_mid_bound (o : Label) (n : ℕ) :
    ‖(candidateReturn o n).comp (forcingWeak chartNu)‖≤
      (midBound (allColumnMasses (inverseMatrix o n)) (center o):ℝ) := by
  have he : (candidateReturn o n).comp (forcingWeak chartNu) =
      transportFlat ((flatReturn o n).comp (embedWeak chartNu)) := by
    simp only [candidateReturn, flatReturn, forcingWeak, transportFlat, ContinuousLinearMap.comp_assoc]
  rw [he]
  exact transportFlat_bound ((flatReturn o n).comp (embedWeak chartNu)) _ (flat_mid_cap o n)

theorem candidate_euler_bound (o : Label) (n : ℕ) :
    ‖(candidateReturn o n).comp (eulerOf chartNu)‖≤
      (derivBound (allColumnMasses (inverseMatrix o n)) (center o):ℝ) := by
  have he : (candidateReturn o n).comp (eulerOf chartNu) =
      transportFlat ((flatReturn o n).comp (weakEuler chartNu)) := by
    simp only [candidateReturn, flatReturn, eulerOf, transportFlat, ContinuousLinearMap.comp_assoc]
  rw [he]
  exact transportFlat_bound ((flatReturn o n).comp (weakEuler chartNu)) _ (flat_euler_cap o n)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
