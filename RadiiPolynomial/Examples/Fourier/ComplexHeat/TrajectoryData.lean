import RadiiPolynomial.Examples.Fourier.ComplexHeat.Replay

/-!
Interpretation of the saved polynomial coefficients, in step-major, degree,
nonnegative mode, component order. Each floating-point word is interpreted
as an exact dyadic rational.
-/

noncomputable section
open scoped ENNReal unitInterval Topology
open Set Filter
open RadiiPolynomial.WeightedLp

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

private def tapeBytes : ByteArray := (include_str "trajectory.hex").toUTF8

private def hexDigit (c : UInt8) : ℕ :=
  if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

private def tapeWord (i : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc offset => 16 * acc + hexDigit tapeBytes[16*i + offset]!) 0

private def decodeFloat (word : ℕ) : ℚ :=
  let exp : ℕ := word / 2^52 % 2048
  let significand : ℕ := word % 2^52 + if exp = 0 then 0 else 2^52
  let exponent := if exp = 0 then (-1074 : ℤ) else (exp : ℤ) - 1075
  let sign : ℚ := if word / 2^63 = 0 then 1 else -1
  sign * (significand : ℚ) * (2 : ℚ)^exponent

def reconstructedPair (i j : ℕ) (k : ℤ) : ℚ × ℚ :=
  if i < 256 ∧ j < 21 ∧ k.natAbs ≤ 25 then
    let index := ((i * 21 + j) * 26 + k.natAbs) * 2
    ⟨decodeFloat (tapeWord index), decodeFloat (tapeWord (index + 1))⟩
  else (0, 0)

/-- The imported dyadic coordinates. Positive spatial modes are reflected evenly. -/
def reconstructedCoeff (i j : ℕ) (k : ℤ) : ℂ :=
  ⟨(reconstructedPair i j k).1, (reconstructedPair i j k).2⟩

def timeMonomial (t : ℝ) (j : ℕ) : ℂ := (t : ℂ)^j

def timeMonomialDeriv (t : ℝ) (j : ℕ) : ℂ := (j : ℂ) * (t : ℂ)^(j-1)

def spatialVector (weight : ℤ → ℂ) (i j : ℕ) : State :=
  ∑ k ∈ endpointModes, WeightedLp.single k (weight k * reconstructedCoeff i j k)

def polyFun (weight : ℤ → ℂ) (i : ℕ) (t : ℝ) : State :=
  ∑ j ∈ Finset.range 21, timeMonomial t j • spatialVector weight i j

theorem continuous_polyFun (weight : ℤ → ℂ) (i : ℕ) : Continuous (polyFun weight i) := by
  unfold polyFun timeMonomial
  fun_prop

/-- The polynomial centers represented on the exact continuous trajectory space. -/
def reconstructedCenter (i : ℕ) : Segment State :=
  ⟨fun t => polyFun (fun _ => 1) i t, (continuous_polyFun _ _).comp continuous_subtype_val⟩

def slope (i : ℕ) (t : ℝ) : State :=
  ∑ j ∈ Finset.range 21, timeMonomialDeriv t j • spatialVector (fun _ => 1) i j

theorem continuous_slope (i : ℕ) : Continuous (slope i) := by
  unfold slope timeMonomialDeriv
  fun_prop

/-- The residual, with the Laplacian applied directly to the finite spatial series. -/
def reconstructedDefect (i : ℕ) : Segment State :=
  (⟨fun t => slope i t, (continuous_slope i).comp continuous_subtype_val⟩ : Segment State) -
    replayIncrement i •
      (⟨fun t => polyFun (fun k => heatSymbol k) i t,
        (continuous_polyFun _ _).comp continuous_subtype_val⟩ : Segment State) -
    quadraticPath (heatBilinear (replayIncrement i)) (reconstructedCenter i)

private theorem coeff_polyFun_weight (w : ℤ → ℂ) (i : ℕ) (t : ℝ) (k : ℤ) :
    coeff (polyFun w i t) k = w k * coeff (polyFun (fun _ => 1) i t) k := by
  simp only [polyFun, coeff_sum, coeff_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [spatialVector, spatialVector, coeff_sum_single, coeff_sum_single]
  by_cases hk : k ∈ endpointModes
  · simp only [ite_eq_left hk, one_mul]
    ring
  · simp [hk]

private theorem reconstructed_derivative
    (i : ℕ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    HasDerivAt (fun s : ℝ => coeff (segmentExtend (reconstructedCenter i) s) k)
      (replayIncrement i * heatSymbol k * coeff (segmentExtend (reconstructedCenter i) t) k +
        coeff (heatBilinear (replayIncrement i) (segmentExtend (reconstructedCenter i) t)
          (segmentExtend (reconstructedCenter i) t)) k +
        coeff (segmentExtend (reconstructedDefect i) t) k) t := by
  have hpoly : HasDerivAt (fun s => coeff (polyFun (fun _ => 1) i s) k)
      (coeff (slope i t) k) t := by
    simp only [polyFun, slope, coeff_sum, coeff_smul, Pi.smul_apply, smul_eq_mul,
      timeMonomial, timeMonomialDeriv]
    apply HasDerivAt.fun_sum
    intro j _
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow j).mul_const
      (coeff (spatialVector (fun _ => 1) i j) k)
    simpa using h
  have heq : (fun s : ℝ => coeff (polyFun (fun _ => 1) i s) k) =ᶠ[𝓝 t]
      (fun s : ℝ => coeff (segmentExtend (reconstructedCenter i) s) k) :=
    Filter.Eventually.mono (IsOpen.mem_nhds isOpen_Ioo ht) fun s hs => by
      simp [segmentExtend, reconstructedCenter, projIcc_of_mem zero_le_one
        (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1.le, hs.2.le⟩)]
  apply (hpoly.congr_of_eventuallyEq heq.symm).congr_deriv
  have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  simp only [segmentExtend, projIcc_of_mem zero_le_one hmem, reconstructedDefect,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, coeff_sub, Pi.sub_apply,
    coeff_smul, Pi.smul_apply, smul_eq_mul, quadraticPath, ContinuousMap.coe_mk,
    reconstructedCenter]
  rw [coeff_polyFun_weight (fun k : ℤ => (heatSymbol k : ℂ)) i t k]
  ring

private def coefficientMajorant (i j : ℕ) (k : ℤ) : ℚ :=
  |(reconstructedPair i j k).1| + |(reconstructedPair i j k).2|

private def centerMajorant (i : ℕ) : ℚ :=
  ∑ j ∈ Finset.range 21, ∑ k ∈ endpointModes, coefficientMajorant i j k

/-- The exact dyadic center bound is independently replayed against all 256 rows. -/
theorem centerMajorant_pass : ∀ i : Fin 256, centerMajorant i.val ≤ (replayRow i.val).centerNorm := by
  native_decide

theorem reconstructedCenter_bound (i : ℕ) (hi : i < 256) :
    ‖reconstructedCenter i‖ ≤ ((replayRow i).centerNorm : ℝ) := by
  have hq := Rat.cast_le (K := ℝ).2 (centerMajorant_pass ⟨i, hi⟩)
  refine le_trans ?_ hq
  have ha (j : ℕ) (k : ℤ) : 0 ≤ coefficientMajorant i j k :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hc : 0 ≤ centerMajorant i :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ha j k
  apply (ContinuousMap.norm_le _ (Rat.cast_nonneg.2 hc)).2
  intro t
  change ‖polyFun (fun _ => 1) i t‖ ≤ (centerMajorant i : ℝ)
  simp only [polyFun, centerMajorant, Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  have ht : ‖timeMonomial t j‖ ≤ 1 := by
    rw [timeMonomial, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact pow_le_one₀ t.property.1 t.property.2
  calc
    _ ≤ ‖spatialVector (fun _ => 1) i j‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ ≤ _ := by
      unfold spatialVector
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [WeightedLp.norm_single, WeightedScalar.fiberTrivialization_weight, one_mul, mul_one]
      have h := Complex.norm_le_abs_re_add_abs_im (reconstructedCoeff i j k)
      simpa [coefficientMajorant, reconstructedCoeff, Rat.cast_add, Rat.cast_abs] using h

def pairEmbedding : ℚ × ℚ →+ ℂ where
  toFun x := ⟨x.1, x.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

private def pairEval (i : ℕ) (t : ℚ) (k : ℤ) : ℚ × ℚ :=
  if k ∈ endpointModes then
    ∑ j ∈ Finset.range 21,
      (t^j * (reconstructedPair i j k).1, t^j * (reconstructedPair i j k).2)
  else 0

private theorem coeff_polyFun_rat (i : ℕ) (t : ℚ) (k : ℤ) :
    coeff (polyFun (fun _ => 1) i (t : ℝ)) k = pairEmbedding (pairEval i t k) := by
  simp only [polyFun, coeff_sum, coeff_smul, Pi.smul_apply, smul_eq_mul, pairEval, spatialVector]
  have hv (j : ℕ) : (∑ x ∈ endpointModes,
      coeff (WeightedLp.single (E := WeightedScalar ℂ (fun _ : ℤ => (1 : ℝ))) (p := 1) x
        (1 * reconstructedCoeff i j x)) k) =
      if k ∈ endpointModes then reconstructedCoeff i j k else 0 := by
    rw [← coeff_sum, coeff_sum_single]
    simp
  simp_rw [hv]
  by_cases hk : k ∈ endpointModes
  · simp only [ite_eq_left hk, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [timeMonomial, ← Complex.ofReal_pow]
    apply Complex.ext
    · change ((↑((t : ℝ)^j) : ℂ) * reconstructedCoeff i j k).re = ↑(t^j * (reconstructedPair i j k).1)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Rat.cast_mul, Rat.cast_pow]
      rfl
    · change ((↑((t : ℝ)^j) : ℂ) * reconstructedCoeff i j k).im = ↑(t^j * (reconstructedPair i j k).2)
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Rat.cast_mul, Rat.cast_pow]
      rfl
  · simp [hk]

private def pairInitial (k : ℤ) : ℚ × ℚ :=
  (if k = 0 then 50 else if k = 1 ∨ k = -1 then -25 else 0, 0)

private theorem coeff_initial_pair (k : ℤ) :
    coeff initialState k = pairEmbedding (pairInitial k) := by
  rw [coeff_initialState]
  unfold pairInitial
  split_ifs <;> apply Complex.ext <;> norm_num [pairEmbedding]

private def pairJump (i : ℕ) (k : ℤ) : ℚ × ℚ :=
  (if i = 0 then pairInitial k else pairEval (i - 1) 1 k) - pairEval i 0 k

private def pairArchiveGap (k : ℤ) : ℚ × ℚ := pairEval 255 1 k - endpointRow k

private def pairMajorant (a : ℤ → ℚ × ℚ) : ℚ :=
  ∑ k ∈ endpointModes, (|(a k).1| + |(a k).2|)

private theorem norm_le_pairMajorant (x : State) (a : ℤ → ℚ × ℚ)
    (hc : ∀ k, coeff x k = pairEmbedding (a k))
    (hs : ∀ k ∉ endpointModes, a k = 0) : ‖x‖ ≤ (pairMajorant a : ℝ) := by
  rw [state_norm_eq, tsum_eq_sum (s := endpointModes) (fun k hk => by rw [hc k, hs k hk]; simp)]
  unfold pairMajorant
  push_cast
  apply Finset.sum_le_sum
  intro k _
  rw [hc k]
  exact Complex.norm_le_abs_re_add_abs_im _

private theorem jumpMajorant_pass :
    ∀ i : Fin 256, pairMajorant (pairJump i.val) ≤ (replayRow i.val).jump := by
  native_decide

private theorem archiveMajorant_pass : pairMajorant pairArchiveGap ≤ (1 / 10^8 : ℚ) := by
  native_decide

theorem reconstructedJump_bound (i : ℕ) (hi : i < 256) :
    ‖(if i = 0 then initialState else reconstructedCenter (i - 1) 1) - reconstructedCenter i 0‖ ≤
      ((replayRow i).jump : ℝ) := by
  have ha : ∀ j k, coeff (reconstructedCenter j 1) k = pairEmbedding (pairEval j 1 k) :=
    fun j k => by simpa [reconstructedCenter] using coeff_polyFun_rat j 1 k
  have hb : ∀ j k, coeff (reconstructedCenter j 0) k = pairEmbedding (pairEval j 0 k) :=
    fun j k => by simpa [reconstructedCenter] using coeff_polyFun_rat j 0 k
  refine (norm_le_pairMajorant _ (pairJump i) ?_ ?_).trans (Rat.cast_le.2 (jumpMajorant_pass ⟨i, hi⟩))
  · intro k
    rw [coeff_sub, Pi.sub_apply, hb, pairJump, map_sub]
    by_cases hz : i = 0
    · simpa [hz] using coeff_initial_pair k
    · simpa [hz] using ha (i - 1) k
  · intro k hk
    have hout : k < -25 ∨ 25 < k := by
      simp only [endpointModes, Finset.mem_Icc] at hk
      omega
    have h0 : k ≠ 0 := by omega
    have h1 : ¬(k = 1 ∨ k = -1) := by omega
    simp [pairJump, pairEval, pairInitial, hk, h0, h1]

theorem reconstructedArchive_bound :
    ‖reconstructedCenter 255 1 - endpointCenter‖ ≤ (1 / 10^8 : ℝ) := by
  have hn := Rat.cast_le (K := ℝ).2 archiveMajorant_pass
  push_cast at hn
  refine (norm_le_pairMajorant _ pairArchiveGap ?_ ?_).trans hn
  · intro k
    rw [coeff_sub, Pi.sub_apply, pairArchiveGap, map_sub, coeff_endpointCenter]
    have hc : coeff (reconstructedCenter 255 1) k = pairEmbedding (pairEval 255 1 k) := by
      simpa [reconstructedCenter] using coeff_polyFun_rat 255 1 k
    rw [hc]
    congr 1
    apply Complex.ext <;> simp [pairEmbedding, Complex.mul_re, Complex.mul_im]
  · intro k hk
    simp [pairArchiveGap, pairEval, endpointRow, hk]

/-- Only the analytic defect enclosure remains for the explicit polynomial witness. -/
structure ReconstructionBounds : Prop where
  defect : ∀ i < 256, ‖reconstructedDefect i‖ ≤ ((replayRow i).defect : ℝ)

def replayInputOfBounds (h : ReconstructionBounds) : ReplayInput where
  center := reconstructedCenter
  defect := reconstructedDefect
  centerBound := reconstructedCenter_bound
  defectBound := h.defect
  jumpBound := reconstructedJump_bound
  derivative := fun i _ t ht k => reconstructed_derivative i t ht k
  archiveBound := reconstructedArchive_bound

/-- The numerical witness is fixed by the decoded polynomial data. Supplying its
verified defect enclosures gives the chained coefficient existence and the
physical endpoint separation. -/
theorem reconstructed_exact_endpoint (h : ReconstructionBounds) :
    ∃ U : ReplaySolution (replayInputOfBounds h),
      ‖U.trajectory 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) ∧
      (1320987 / 1000 : ℝ) ≤ ‖U.trajectory 255 1 - conjReflection (U.trajectory 255 1)‖ ∧
      ∃ x : ℝ, (profile (U.trajectory 255 1) x).im ≠ 0 ∧
        profile (U.trajectory 255 1) x ≠ profile (conjReflection (U.trajectory 255 1)) x :=
  reconstructed_endpoint (replayInputOfBounds h)

end RadiiPolynomial.Examples.Fourier.ComplexHeat
