import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.GaugeCheck

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix (coord)
open scoped BigOperators
noncomputable section
attribute [local irreducible] dim scale residualDen center gauges centerState

theorem center_mode_coeff (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (centerState o) (.mode n j k) =
      (fieldAt (center o) n.val j.val k : ℂ) / (scale : ℂ) := by
  by_cases hk : k.natAbs ≤ 100
  · have hs : sourceIndex n.val j.val k < dim := by
      have hn := n.isLt
      have hj := j.isLt
      unfold sourceIndex dim
      omega
    have hi : indexOf (.mode n j k) = some ⟨sourceIndex n.val j.val k, hs⟩ := by
      simp only [indexOf, dite_eq_left hk]
    rw [← slot_index hi, center_head_coeff]
    simp [fieldAt, n.isLt, j.isLt, hk, coord]
  · rw [center_tail_coeff o _ (index_none_mode.mpr (Nat.lt_of_not_ge hk))]
    simp [fieldAt, hk]

private def modeNum (l : Fin 201) : Int := (l.val : Int) - 100

private theorem modeNum_range (l : Fin 201) : (modeNum l).natAbs ≤ 100 := by
  have hl := l.isLt
  unfold modeNum
  omega

/-- Isolate the scalar slots and keep a three-index sum over the center's mode support. -/
theorem center_decomposition (o : Label) :
    centerState o =
      lpOneAlg.single .frequency ((frequency (center o) : ℂ) / (scale : ℂ)) +
      lpOneAlg.single .rate ((exponent (center o) : ℂ) / (scale : ℂ)) +
      ∑ n : Fin 2, ∑ j : Fin 3, ∑ l : Fin 201,
        lpOneAlg.single (.mode n j (modeNum l))
          ((fieldAt (center o) n.val j.val (modeNum l) : ℂ) / (scale : ℂ)) := by
  apply lpOneAlg.ext_toRealSeq
  funext p
  simp_rw [← lpOneAlg.coeffCLM_apply (𝕜 := ℂ) (E := WeightedScalar ℂ w) p]
  simp only [map_add, map_sum, lpOneAlg.coeffCLM_apply, lpOneAlg.toRealSeq_single]
  cases p with
  | frequency => simp [center_frequency]
  | rate => simp [center_rate]
  | mode n j k =>
    rw [center_mode_coeff]
    by_cases hk : k.natAbs ≤ 100
    · let l : Fin 201 := ⟨(k+100).toNat, by omega⟩
      have hl : modeNum l = k := by dsimp [modeNum, l]; omega
      have he (b : Fin 201) : k = modeNum b ↔ b = l := by
        constructor
        · intro h
          apply Fin.ext
          dsimp [modeNum, l] at h ⊢
          omega
        · rintro rfl
          exact hl.symm
      fin_cases n <;> fin_cases j <;>
        simp [Fin.sum_univ_two, Fin.sum_univ_three, he, hl, Finset.sum_ite_eq']
    · have he (b : Fin 201) : k ≠ modeNum b := by
        intro h
        exact hk (h ▸ modeNum_range b)
      simp [fieldAt, hk, he]

theorem mode_linear_coeff (x : State) (n : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (modeLinear x) (.mode n j k) =
      ∑ l : Fin 3, ((linearEntry j.val l.val : Int) : ℂ) / 6 *
        lpOneAlg.toRealSeq x (.mode n l k) := by
  let evalOut := lpOneAlg.coeffCLM (E := WeightedScalar ℂ weak) (.mode n j k)
  let evalIn (l : Fin 3) := lpOneAlg.coeffCLM (E := WeightedScalar ℂ w) (.mode n l k)
  have he : evalOut.comp modeLinear =
      ∑ l : Fin 3, (((linearEntry j.val l.val : Int) : ℂ) / 6) • evalIn l := by
    apply lpOneAlg.continuousLinearMap_ext
    intro p
    simp only [evalOut, evalIn, ContinuousLinearMap.comp_apply, modeLinear_single,
      sum_apply, smul_apply, smul_eq_mul, lpOneAlg.coeffCLM_apply, lpOneAlg.toRealSeq_single]
    cases p with
    | frequency => simp [linearMode, lpOneAlg.toRealSeq_zero]
    | rate => simp [linearMode, lpOneAlg.toRealSeq_zero]
    | mode m c t =>
      simp only [linearMode]
      rw [← lpOneAlg.coeffCLM_apply (𝕜 := ℂ) (E := WeightedScalar ℂ weak) (.mode n j k)]
      simp only [map_sum, lpOneAlg.coeffCLM_apply, lpOneAlg.toRealSeq_single]
      by_cases h : n = m ∧ k = t
      · rcases h with ⟨rfl, rfl⟩
        simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite]
      · have hne (i l : Fin 3) : Slot.mode n i k ≠ Slot.mode m l t := by
          intro hh
          rcases Slot.mode.inj hh with ⟨hn, _, hk⟩
          exact h ⟨hn, hk⟩
        simp [hne]
  simpa only [evalOut, evalIn, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    smul_eq_mul, lpOneAlg.coeffCLM_apply] using DFunLike.congr_fun he x

theorem mode_remove_gauges (o : Label) (x : State) (p : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (lorenzRows o x) (.mode p j k) =
      lpOneAlg.toRealSeq (modeLinear x) (.mode p j k) +
      lpOneAlg.toRealSeq (quadratic x x) (.mode p j k) := by
  simp [lorenzRows, quadMap, gaugeConst, gaugeLinear, add_apply,
    ContinuousLinearMap.smulRight_apply, lpOneAlg.toRealSeq_add, lpOneAlg.toRealSeq_single,
    lpOneAlg.toRealSeq_smul]

private theorem right_atom_face (p q : Slot) (L : State →L[ℂ] ℂ)
    (h : ∀ r, lpOneAlg.toRealSeq (atom p r) q = L (lpOneAlg.single r 1)) (x : State) :
    lpOneAlg.toRealSeq (quadratic (lpOneAlg.single p 1) x) q = L x := by
  have he : (lpOneAlg.coeffCLM (E := WeightedScalar ℂ weak) q).comp
      (quadratic (lpOneAlg.single p 1)) = L := by
    apply lpOneAlg.continuousLinearMap_ext
    intro r
    rw [ContinuousLinearMap.comp_apply, quadratic_single, lpOneAlg.coeffCLM_apply]
    exact h r
  exact DFunLike.congr_fun he x

private theorem frequency_left_face (x : State) (n : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (quadratic (lpOneAlg.single .frequency 1) x) (.mode n j k) =
      (Complex.I * (k : ℂ)) * lpOneAlg.toRealSeq x (.mode n j k) := by
  let L := (Complex.I * (k : ℂ)) • (lpOneAlg.coeffCLM (E := WeightedScalar ℂ w) (.mode n j k))
  change _ = L x
  apply right_atom_face _ _ L
  intro r
  cases r with
  | frequency => simp [L, atom, select, lpOneAlg.toRealSeq_zero, lpOneAlg.toRealSeq_single]
  | rate => simp [L, atom, select, lpOneAlg.toRealSeq_zero, lpOneAlg.toRealSeq_single]
  | mode b c t =>
    by_cases h : Slot.mode n j k = Slot.mode b c t
    · obtain ⟨rfl, rfl, rfl⟩ := Slot.mode.inj h
      simp [L, atom, select, lpOneAlg.toRealSeq_single]
    · simp [L, atom, select, lpOneAlg.toRealSeq_single, h]

private theorem rate_left_face (x : State) (n : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (quadratic (lpOneAlg.single .rate 1) x) (.mode n j k) =
      (n.val : ℂ) * lpOneAlg.toRealSeq x (.mode n j k) := by
  let L := (n.val : ℂ) • (lpOneAlg.coeffCLM (E := WeightedScalar ℂ w) (.mode n j k))
  change _ = L x
  apply right_atom_face _ _ L
  intro r
  cases r with
  | frequency => simp [L, atom, select, lpOneAlg.toRealSeq_zero, lpOneAlg.toRealSeq_single]
  | rate => simp [L, atom, select, lpOneAlg.toRealSeq_zero, lpOneAlg.toRealSeq_single]
  | mode b c t =>
    by_cases h : Slot.mode n j k = Slot.mode b c t
    · obtain ⟨rfl, rfl, rfl⟩ := Slot.mode.inj h
      simp [L, atom, select, lpOneAlg.toRealSeq_single]
    · simp [L, atom, select, lpOneAlg.toRealSeq_single, h]

private def convComp (j : Fin 3) : Fin 3 := if j = 1 then 2 else 1
private def convSign (j : Fin 3) : ℂ := if j = 0 then 0 else if j = 1 then 1 else -1

private def remaining (n m : Fin 2) : Fin 2 :=
  ⟨n.val - m.val, lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩

private theorem atom_mode_face (m b n : Fin 2) (i c j : Fin 3) (l t k : Int) :
    lpOneAlg.toRealSeq (atom (.mode m i l) (.mode b c t)) (.mode n j k) =
      if i = 0 ∧ m.val + b.val = n.val ∧ c = convComp j ∧ l + t = k
      then convSign j else 0 := by
  by_cases hdeg : m.val + b.val < 2
  · have hlev : n = (⟨m.val + b.val, hdeg⟩ : Fin 2) ↔ m.val + b.val = n.val := by
      rw [Fin.ext_iff]
      exact eq_comm
    have hfreq : k = l + t ↔ l + t = k := eq_comm
    by_cases hi : i = 0
    · subst i
      fin_cases c <;> fin_cases j <;>
        simp [atom, select, hdeg, lpOneAlg.toRealSeq_single, lpOneAlg.toRealSeq_zero,
          convComp, convSign, hlev, hfreq]
    · simp [atom, select, hdeg, hi, lpOneAlg.toRealSeq_zero]
  · have hn : m.val + b.val ≠ n.val := by have h := n.isLt; omega
    simp [atom, select, hdeg, hn, lpOneAlg.toRealSeq_zero]

private theorem mode_left_face (x : State) (m n : Fin 2) (i j : Fin 3) (l k : Int) :
    lpOneAlg.toRealSeq (quadratic (lpOneAlg.single (.mode m i l) 1) x) (.mode n j k) =
      if i = 0 ∧ m.val ≤ n.val then
        convSign j * lpOneAlg.toRealSeq x (.mode (remaining n m) (convComp j) (k - l))
      else 0 := by
  by_cases h : i = 0 ∧ m.val ≤ n.val
  · rw [ite_eq_left h]
    let L := (convSign j) • (lpOneAlg.coeffCLM (E := WeightedScalar ℂ w)
      (.mode (remaining n m) (convComp j) (k - l)))
    change _ = L x
    apply right_atom_face _ _ L
    intro r
    cases r with
    | frequency => simp [L, atom, select, lpOneAlg.toRealSeq_zero, lpOneAlg.toRealSeq_single]
    | rate => simp [L, atom, select, lpOneAlg.toRealSeq_zero, lpOneAlg.toRealSeq_single]
    | mode b c t =>
      have he : Slot.mode (remaining n m) (convComp j) (k-l) = Slot.mode b c t ↔
          (i = 0 ∧ m.val + b.val = n.val ∧ c = convComp j ∧ l+t=k) := by
        simp only [Slot.mode.injEq, h.1, true_and, Fin.ext_iff, remaining]
        have hmn := h.2
        omega
      simp only [atom_mode_face, L, smul_apply, smul_eq_mul, lpOneAlg.coeffCLM_apply,
        lpOneAlg.toRealSeq_single, he, mul_ite, mul_one, mul_zero]
  · rw [ite_eq_right h]
    change _ = (0 : State →L[ℂ] ℂ) x
    apply right_atom_face _ _ 0
    intro r
    cases r with
    | frequency => simp [atom, select, lpOneAlg.toRealSeq_zero]
    | rate => simp [atom, select, lpOneAlg.toRealSeq_zero]
    | mode b c t =>
      have hbad : ¬ (i = 0 ∧ m.val + b.val = n.val ∧ c = convComp j ∧ l+t=k) := by
        intro hh
        exact h ⟨hh.1, by omega⟩
      simp [atom_mode_face, hbad]

private theorem list_range_sum {α : Type*} [AddCommMonoid α] (N : Nat) (f : Nat → α) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.val := by
  have he : (List.range N).map f = List.ofFn (fun i : Fin N => f i.val) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [he, List.sum_ofFn]

private theorem cast_xyCoefficient (v : Array GI) (j n : Nat) (k : Int) :
    (xyCoefficient v j n k : ℂ) =
      ∑ m : Fin (n+1), ∑ l : Fin 201,
        (fieldAt v m.val 0 (modeNum l) : ℂ) * (fieldAt v (n-m.val) j (k-modeNum l) : ℂ) := by
  unfold xyCoefficient
  simp_rw [list_range_sum]
  simp [map_sum, map_mul, modeNum]

private theorem coeff_quadratic_scaled_left (p q : Slot) (z : ℂ) (x : State) :
    lpOneAlg.toRealSeq (quadratic (lpOneAlg.single p (z / (scale : ℂ))) x) q =
      (z / (scale : ℂ)) * lpOneAlg.toRealSeq (quadratic (lpOneAlg.single p 1) x) q := by
  rw [lpOneAlg.single_smul p (z / (scale : ℂ)), map_smul, smul_apply]
  simp [lpOneAlg.toRealSeq_smul, smul_eq_mul]

private theorem mode_convolution (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) :
    (∑ m : Fin 2, ∑ l : Fin 201,
      if m.val ≤ n.val then
        (fieldAt (center o) m.val 0 (modeNum l) : ℂ) / (scale : ℂ) *
        (convSign j * ((fieldAt (center o) (n.val-m.val) (convComp j).val (k-modeNum l) : ℂ) /
          (scale : ℂ)))
      else 0) =
    convSign j * ((xyCoefficient (center o) (convComp j).val n.val k : ℂ) / (scale : ℂ)^2) := by
  have hs : (scale : ℂ) ≠ 0 := by norm_num [scale]
  rw [cast_xyCoefficient]
  simp only [Finset.sum_div, Finset.mul_sum]
  fin_cases n
  · simp
    apply Finset.sum_congr rfl
    intro l _
    field_simp
  · simp [Fin.sum_univ_two]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro l _ <;> field_simp

private theorem center_quadratic_face (o : Label) (n : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (quadratic (centerState o) (centerState o)) (.mode n j k) =
      (Complex.I * (k : ℂ) * ((frequency (center o) : ℂ) / (scale : ℂ)) +
        (n.val : ℂ) * ((exponent (center o) : ℂ) / (scale : ℂ))) *
        ((fieldAt (center o) n.val j.val k : ℂ) / (scale : ℂ)) +
      convSign j * ((xyCoefficient (center o) (convComp j).val n.val k : ℂ) / (scale : ℂ)^2) := by
  let L := (lpOneAlg.coeffCLM (𝕜 := ℂ) (E := WeightedScalar ℂ weak) (.mode n j k)).comp
    (quadratic.flip (centerState o))
  change L (centerState o) = _
  rw [center_decomposition o]
  simp only [map_add, map_sum, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    lpOneAlg.coeffCLM_apply, coeff_quadratic_scaled_left, frequency_left_face, rate_left_face,
    mode_left_face, center_mode_coeff]
  simp [Fin.sum_univ_three, mul_ite, remaining]
  have hconv := mode_convolution o n j k
  simp at hconv
  rw [hconv]
  ring

theorem mode_rows_center (o : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Label) (n : Fin 2) (j : Fin 3) (k : Int) :
    lpOneAlg.toRealSeq (lorenzRows o (centerState o)) (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier.Slot.mode n j k) =
      ((residualAt (center o) n.val j.val k : RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.GI) : ℂ) / (residualDen : ℂ) := by
  rw [mode_remove_gauges, mode_linear_coeff, center_quadratic_face]
  simp only [center_mode_coeff]
  have hs : (scale : ℂ) ≠ 0 := by norm_num [scale]
  fin_cases j <;>
    simp [Fin.sum_univ_three, convSign, convComp, linearEntry, residualAt, residualDen,
      GaussianInt.toComplex_def', map_mul, map_add, map_sub, map_ofNat, map_natCast] <;>
    field_simp <;> ring

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle.Residual
