import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.OperatorBounds

/-! Norm bounds on the actual decoded center and inverse data. The inverse's
cosine columns are extended to the full signed coefficient carrier by splitting
the contribution equally across the two nonzero spatial input signs. -/

noncomputable section

open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation

set_option maxRecDepth 2048

private theorem coeff_norm_from_finite (u : Family) (f : Grid → ℚ)
    (h : ∀ n, toRealSeq u n =
      if n ∈ modeBox then ((f n : ℝ) : ℂ) else 0) :
    ‖u‖ = ((∑ n ∈ modeBox, |f n| : ℚ) : ℝ) := by
  rw [norm_eq_tsum, tsum_eq_sum (s := modeBox) (fun n hn => by
      rw [norm_eq_abs_toReal_mul_weight, h n, ite_eq_right hn, norm_zero, zero_mul]), Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [norm_eq_abs_toReal_mul_weight, h n, ite_eq_left hn,
    WeightedScalar.fiberTrivialization_weight, unitWeight, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]

private def centerAt (n : Grid) : ℚ :=
  centerCoefficient n.1.natAbs n.2.1.natAbs n.2.2.natAbs

private theorem center_mass :
    (∑ n ∈ modeBox, |centerAt n|) ≤ (381/1000 : ℚ) := by native_decide

theorem approximation_norm_bound : ‖approximation‖ ≤ 381/1000 := by
  rw [coeff_norm_from_finite approximation centerAt (fun n => approximation_coeff n)]
  have h : ((∑ n ∈ modeBox, |centerAt n| : ℚ) : ℝ) ≤ ((381/1000 : ℚ) : ℝ) :=
    Rat.cast_le.mpr center_mass
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

private def inverseAt (j : ℕ) (n : Grid) : ℚ :=
  inverseCoefficient n.1.natAbs j n.2.1.natAbs n.2.2.natAbs /
    (if j = 0 then 1 else 2)

private theorem inverse_mass :
    ∀ j : Fin 21, (∑ n ∈ modeBox, |inverseAt j n|) ≤ (4659/200 : ℚ) := by native_decide

def inverseFiniteColumn (j : ℕ) : Family :=
  ∑ n ∈ modeBox, single n ((inverseAt j n : ℝ) : ℂ)

theorem inverseFiniteColumn_norm_bound (j : ℕ) (hj : j ≤ 20) :
    ‖inverseFiniteColumn j‖ ≤ 4659/200 := by
  have hcoeff (n : Grid) : toRealSeq (inverseFiniteColumn j) n =
      if n ∈ modeBox then ((inverseAt j n : ℝ) : ℂ) else 0 := by
    rw [inverseFiniteColumn, toRealSeq_finset_sum]
    simp only [toRealSeq_single]
    simp
  rw [coeff_norm_from_finite (inverseFiniteColumn j) (inverseAt j) hcoeff]
  have h : ((∑ n ∈ modeBox, |inverseAt j n| : ℚ) : ℝ) ≤ ((4659/200 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (inverse_mass ⟨j, by omega⟩)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

private def inverseColumn (j : Grid) : Family :=
  if j.1.natAbs ≤ 20 then inverseFiniteColumn j.1.natAbs * familyAtom (0,j.2)
  else inverseLaplacianTail 20 (familyAtom j)

theorem norm_familyAtom (j : Grid) : ‖familyAtom j‖ = 1 := by
  rw [norm_single, WeightedScalar.fiberTrivialization_weight, unitWeight, mul_one, norm_one]

private theorem inverseColumn_bound (j : Grid) : ‖inverseColumn j‖ ≤ 4659/200 := by
  unfold inverseColumn
  split_ifs with h
  · exact (norm_mul_le _ _).trans (by
      rw [norm_familyAtom, mul_one]
      exact inverseFiniteColumn_norm_bound _ h)
  · calc
      ‖inverseLaplacianTail 20 (familyAtom j)‖ ≤ 1 / (Real.pi * (20 + 1)) ^ 2 := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_familyAtom, mul_one]
        exact inverseLaplacianTail_norm 20
      _ ≤ 4659/200 := by
        have hπ : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
        have hpos : 0 < (Real.pi * (20 + 1)) ^ 2 := by positivity
        apply (div_le_iff₀ hpos).mpr
        nlinarith [sq_nonneg (Real.pi - 1)]

def regeneratedInverse : Family →L[ℂ] Family :=
  liftCLM inverseColumn (4659 / 200) fun j => by
    rw [WeightedScalar.fiberTrivialization_weight, unitWeight, mul_one]
    exact inverseColumn_bound j

theorem regeneratedInverse_norm : ‖regeneratedInverse‖ ≤ 4659 / 200 := by
  apply ContinuousLinearMap.opNorm_le_bound
  · norm_num
  · exact norm_liftCLM_apply_le _ _ _

theorem regeneratedInverse_eq_tail (x : Family) (hx : ∀ j : Grid,
    j.1.natAbs ≤ 20 → toRealSeq x j = 0) :
    regeneratedInverse x = inverseLaplacianTail 20 x := by
  rw [← (hasSum_single_mapCLM regeneratedInverse x).tsum_eq,
    ← (hasSum_single_mapCLM (inverseLaplacianTail 20) x).tsum_eq]
  apply tsum_congr
  intro j
  by_cases hj : j.1.natAbs ≤ 20
  · rw [hx _ hj]
    have hz : (single j (0 : ℂ) : Family) = 0 := by rw [single_smul, zero_smul]
    rw [hz, map_zero, map_zero]
  · rw [single_smul, map_smul, map_smul]
    congr 1
    change regeneratedInverse (familyAtom j) = _
    simp [regeneratedInverse, inverseColumn, hj]

theorem regeneratedInverse_atom_shift (n : Grid) (p : ℤ × ℤ) :
    regeneratedInverse (familyAtom (n + (0,p))) =
      regeneratedInverse (familyAtom n) * familyAtom (0,p) := by
  simp only [regeneratedInverse, liftCLM_single, one_smul]
  unfold inverseColumn
  simp only [Prod.fst_add, add_zero]
  by_cases hn : n.1.natAbs ≤ 20
  · simp only [ite_eq_left hn, mul_assoc, single_mul_single, one_mul, Prod.snd_add,
      Prod.mk_add_mk, zero_add]
  · rw [ite_eq_right hn, ite_eq_right hn]
    simp only [inverseLaplacianTail, diagCLM_single, Prod.fst_add, add_zero, mul_one,
      single_mul_single]

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
