import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleMatrix

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.NormMeasures

/-! The exact integer sample defect gives a weighted operator norm
bound and invertibility of the square returned Fourier head. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness

private theorem le_foldl_max (q : ℚ) (l : List ℚ) (b : ℚ)
    (hb : q≤b ∨ q∈l) : q≤l.foldl max b := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons a l ih =>
    apply ih
    rcases hb with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr h

theorem headBound_ratio (x : Array ℕ) (j : Key) :
    finiteHeadMassRatio x j≤headBound x := by
  apply le_foldl_max _ _ _ (Or.inr ?_)
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem headBound_nonneg (x : Array ℕ) : 0≤headBound x :=
  le_foldl_max 0 _ 0 (Or.inl le_rfl)

private theorem head_down_pos : ∀ j : Key, 0<down (mode j.val) := by native_decide

def rawInverseMatrix (a : Array (Array GI)) : Matrix Key Key ℂ :=
  decodeMatrix qDen (A_numerators a)

def rawFieldMatrix (o : Label) (n : ℕ) : Matrix Key Key ℂ :=
  decodeMatrix (3*scale) (nominalNumerators o n)

private theorem head_weight_agrees (j : Key) :
    headWeight chartNu j=nu (mode j.val) := rfl

private theorem head_weight_region (j : Key) :
    (mode j.val).natAbs≤300 := (atKey_supported j).trans (by decide)

private theorem headMasses_at (a : Array (Array GI)) (v : Array GI) (n : ℕ) (j : Key) :
    (headMasses a v n)[j.val]! = ∑ i : Key,
      let e := exactDefect (productArray a v) a v n i j
      up (mode i.val)*(e.re.natAbs+e.im.natAbs) := by
  unfold headMasses
  exact RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup _ j

theorem head_defect_operator (o : Label) (n : ℕ) (a : Array (Array GI))
    (hSafe : ∀ i : Key, ∀ j : Fin 3, safe (GProduct a (center o) i.val j.val)) :
    ∀ j : Key, ∑ i : Key, headWeight chartNu i * ‖(1-rawInverseMatrix a*rawFieldMatrix o n) i j‖ ≤
      (headBound (headMasses a (center o) n):ℝ)*headWeight chartNu j := by
  intro j
  let D := qDen*(3*scale)
  have hD : 0<D := by norm_num [D,qDen,scale]
  have hm : 0<massGrid := by norm_num [massGrid]
  let g := fun i : Key => exactDefect (productArray a (center o)) a (center o) n i j
  have hRow (i : Key) : ‖(1-rawInverseMatrix a*rawFieldMatrix o n) i j‖=‖(g i:ℂ)/(D:ℂ)‖ := by
    rw [rawInverseMatrix,rawFieldMatrix,←decode_numeratorDefect (a:=qDen) (b:=3*scale)
      (by norm_num [qDen]) (by norm_num [scale])]
    unfold g D decodeMatrix
    rw [signed_integer_defect o n a i j hSafe,map_neg,neg_div,norm_neg]
  have hcol (i : Key) : headWeight chartNu i * ‖(1-rawInverseMatrix a*rawFieldMatrix o n) i j‖≤
    (((up (mode i.val)*((g i).re.natAbs+(g i).im.natAbs)):ℕ):ℝ)/((massGrid*D:ℕ):ℝ) := by
    rw [hRow,head_weight_agrees,norm_div,Complex.norm_natCast]
    refine (mul_le_mul (up_sound (head_weight_region i))
      (div_le_div_of_nonneg_right (taxicabCap_sound (g i)) (Nat.cast_nonneg _))
      (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
    push_cast
    ring
  refine (Finset.sum_le_sum (fun i _ =>hcol i)).trans ?_
  rw [←Finset.sum_div,←Nat.cast_sum,←headMasses_at a (center o) n j]
  let x := headMasses a (center o) n
  have hd : (0:ℝ)< down (mode j.val) := by exact_mod_cast head_down_pos j
  have hratio : (finiteHeadMassRatio x j:ℝ)≤(headBound x:ℝ) := by exact_mod_cast headBound_ratio x j
  have hh : (x[j.val]!:ℝ)/((massGrid*D:ℕ):ℝ) =
    (finiteHeadMassRatio x j:ℝ)*((down (mode j.val):ℝ)/massGrid) := by
    unfold finiteHeadMassRatio
    push_cast
    field_simp [ne_of_gt hd,show (qDen:ℝ)≠0 by norm_num [qDen],show (scale:ℝ)≠0 by norm_num [scale],
      show (massGrid:ℝ)≠0 by norm_num [massGrid],D];
      simp only [D,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [hh,head_weight_agrees]
  apply mul_le_mul hratio (down_sound (head_weight_region j))
    (by exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact_mod_cast headBound_nonneg x

theorem sampled_head_injective (o : Label) (n : ℕ) (a : Array (Array GI))
    (hSafe : ∀ i : Key, ∀ j : Fin 3, safe (GProduct a (center o) i.val j.val))
    (h : headBound (headMasses a (center o) n)<1) :
    Function.Injective (matCLM chartNu (rawInverseMatrix a)) :=
  matCLM_injective_of_defect _ _ (rawFieldMatrix o n) _
    (by exact_mod_cast headBound_nonneg (headMasses a (center o) n))
    (by exact_mod_cast h) (head_defect_operator o n a hSafe)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
