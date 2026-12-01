import RadiiPolynomial.Examples.Fourier.ComplexHeat.Duhamel
import RadiiPolynomial.Examples.Fourier.ComplexHeat.ReplayData

/-!
The exact scalar tape is consumed by 256 applications of the local mild
theorem. The analytic inputs to the tape are the actual polynomial paths,
their differential defects, and the bounds on those defects and interface jumps.
-/

noncomputable section
open scoped ENNReal unitInterval
open Set
open RadiiPolynomial.WeightedLp

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

/-- Initial data for the continuation of 50(1−cos(2πx)). -/
def initialState : State :=
  WeightedLp.single 0 (50 : ℂ) + WeightedLp.single (1 : ℤ) (-25 : ℂ) +
    WeightedLp.single (-1 : ℤ) (-25 : ℂ)

theorem coeff_initialState (k : ℤ) :
    coeff initialState k = if k = 0 then 50 else if k = 1 ∨ k = -1 then -25 else 0 := by
  simp only [initialState, coeff_add, Pi.add_apply, coeff_single]
  by_cases hk0 : k = 0
  · subst k
    norm_num [Pi.single_apply]
  by_cases hk1 : k = 1
  · subst k
    norm_num [Pi.single_apply]
  by_cases hkn : k = -1
  · subst k
    norm_num [Pi.single_apply]
  simp [hk0, hk1, hkn]

/-- Each of the two segments is divided into 128 steps. This is the complex
increment of the upper contour, with positive real part on both segments. -/
def replayIncrement (i : ℕ) : ℂ :=
  (replayLength : ℝ) * (⟨1 / 2, if i < 128 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩ : ℂ)

theorem replayIncrement_re (i : ℕ) : (replayIncrement i).re = (replayLength : ℝ) / 2 := by
  simp [replayIncrement, Complex.mul_re, div_eq_mul_inv]

theorem replayIncrement_nonneg (i : ℕ) : 0 ≤ (replayIncrement i).re := by
  rw [replayIncrement_re]
  norm_num [replayLength]

theorem norm_replayIncrement (i : ℕ) : ‖replayIncrement i‖ = (replayLength : ℝ) := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hphase : ‖(⟨1 / 2, if i < 128 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩ : ℂ)‖ = 1 := by
    have h := Complex.sq_norm (⟨1 / 2, if i < 128 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩ : ℂ)
    rw [Complex.normSq_apply] at h
    dsimp only at h
    split_ifs at h ⊢ <;> nlinarith [norm_nonneg (⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ : ℂ),
      norm_nonneg (⟨(1 : ℝ) / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)]
  rw [replayIncrement, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (
    show (0 : ℝ) ≤ (replayLength : ℝ) by norm_num [replayLength])]

def replayMildMap (i : ℕ) (a : State) (u : Segment State) : Segment State :=
  mildMap (heatSemigroup (replayIncrement i) (replayIncrement_nonneg i))
    (continuous_heatSemigroup (replayIncrement i) (replayIncrement_nonneg i))
    (heatBilinear (replayIncrement i)) a u

/-- Analytic input realized by a Fourier–Taylor reconstruction. All numerical
upper bounds refer to the fixed 256-row dyadic table. -/
structure ReplayInput where
  center : ℕ → Segment State
  defect : ℕ → Segment State
  centerBound : ∀ i < 256, ‖center i‖ ≤ ((replayRow i).centerNorm : ℝ)
  defectBound : ∀ i < 256, ‖defect i‖ ≤ ((replayRow i).defect : ℝ)
  jumpBound : ∀ i < 256,
    ‖(if i = 0 then initialState else center (i - 1) 1) - center i 0‖ ≤ ((replayRow i).jump : ℝ)
  derivative : ∀ i < 256, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ,
    HasDerivAt (fun s : ℝ => coeff (segmentExtend (center i) s) k)
      (replayIncrement i * heatSymbol k * coeff (segmentExtend (center i) t) k +
        coeff (heatBilinear (replayIncrement i) (segmentExtend (center i) t)
          (segmentExtend (center i) t)) k +
        coeff (segmentExtend (defect i) t) k) t
  archiveBound : ‖center 255 1 - endpointCenter‖ ≤ (1 / 10 ^ 8 : ℝ)

def replayStart (u : ℕ → Segment State) (i : ℕ) : State :=
  if i = 0 then initialState else u (i - 1) 1

private theorem replayResidual (D : ReplayInput) (i : ℕ) (hi : i < 256)
    (u : ℕ → Segment State)
    (hprev : ∀ j < i, ‖u j - D.center j‖ ≤ ((replayRow j).radius : ℝ)) :
    ‖replayMildMap i (replayStart u i) (D.center i) - D.center i‖ ≤
      (replayIncoming i : ℝ) + ((replayRow i).jump : ℝ) + ((replayRow i).defect : ℝ) := by
  have hres := norm_heatMild_residual_le (replayIncrement i) (replayIncrement_nonneg i)
    (replayStart u i) (D.center i) (D.defect i) (D.derivative i hi)
  refine hres.trans (add_le_add ?_ (D.defectBound i hi))
  by_cases hzero : i = 0
  · simpa [replayStart, replayIncoming, hzero] using D.jumpBound i hi
  · have hend : ‖u (i - 1) 1 - D.center (i - 1) 1‖ ≤ ((replayRow (i - 1)).radius : ℝ) :=
      (((u (i - 1) - D.center (i - 1)).norm_coe_le_norm 1).trans
        (hprev _ (by omega)))
    have hjump := D.jumpBound i hi
    simp only [replayStart, replayIncoming, ite_eq_right hzero] at hjump ⊢
    calc
      _ = ‖u (i - 1) 1 - D.center (i - 1) 1 + (D.center (i - 1) 1 - D.center i 0)‖ := by
        congr 1
        abel
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add hend hjump

/-- The validated mild path, with normalized subintervals and exact joins. -/
structure ReplaySolution (D : ReplayInput) where
  trajectory : ℕ → Segment State
  inBall : ∀ i < 256, ‖trajectory i - D.center i‖ ≤ ((replayRow i).radius : ℝ)
  mild : ∀ i < 256, replayMildMap i (replayStart trajectory i) (trajectory i) = trajectory i
  joins : ∀ i < 256, trajectory i 0 = replayStart trajectory i

private theorem exists_replayPrefix (D : ReplayInput) (n : ℕ) (hn : n ≤ 256) :
    ∃ u : ℕ → Segment State, ∀ i < n, ‖u i - D.center i‖ ≤ ((replayRow i).radius : ℝ) ∧
      replayMildMap i (replayStart u i) (u i) = u i ∧ u i 0 = replayStart u i := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    have hn' : n < 256 := by omega
    obtain ⟨u, hu⟩ := ih (by omega)
    have hδ := replayResidual D n hn' u fun j hj => (hu j hj).1
    have hcheck := replay_rows_pass ⟨n, hn'⟩
    dsimp only [replayRowPasses] at hcheck
    have hr : 0 ≤ ((replayRow n).radius : ℝ) := Rat.cast_nonneg.2 hcheck.1
    have hself : (replayIncoming n : ℝ) + ((replayRow n).jump : ℝ) +
        ((replayRow n).defect : ℝ) +
        ‖replayIncrement n‖ * (2 * ((replayRow n).centerNorm : ℝ) + ((replayRow n).radius : ℝ)) *
          ((replayRow n).radius : ℝ) < ((replayRow n).radius : ℝ) := by
      rw [norm_replayIncrement]
      have h := Rat.cast_lt (K := ℝ).2 hcheck.2.1
      push_cast at h
      exact h
    have hcon : ‖replayIncrement n‖ *
        (2 * (((replayRow n).centerNorm : ℝ) + ((replayRow n).radius : ℝ))) < 1 := by
      rw [norm_replayIncrement]
      have h := Rat.cast_lt (K := ℝ).2 hcheck.2.2
      push_cast at h
      exact h
    obtain ⟨v, hv, hfix, hstart⟩ := exists_heatMildStep _ (replayIncrement_nonneg n)
      (replayStart u n) (D.center n) (D.centerBound _ hn') hδ hr hself.le hcon
    let w := Function.update u n v
    have hstarts (i : ℕ) (hi : i ≤ n) : replayStart w i = replayStart u i := by
      by_cases hzero : i = 0
      · simp [replayStart, hzero]
      · simp [replayStart, hzero, w, Function.update_of_ne (show i - 1 ≠ n by omega)]
    refine ⟨w, fun i hi => ?_⟩
    by_cases h : i = n
    · subst i
      simpa [w, hstarts n le_rfl, replayMildMap] using And.intro hv (And.intro hfix hstart)
    · have hin : i < n := by omega
      have hw : w i = u i := Function.update_of_ne h _ _
      simpa [hw, hstarts i hin.le] using hu i hin

/-- Exact joins and 256 actual mild equations follow from the analytic tape inputs. -/
theorem exists_replaySolution (D : ReplayInput) : Nonempty (ReplaySolution D) := by
  obtain ⟨u, hu⟩ := exists_replayPrefix D 256 le_rfl
  exact ⟨⟨u, fun i hi => (hu i hi).1, fun i hi => (hu i hi).2.1, fun i hi => (hu i hi).2.2⟩⟩

/-- Resetting the local time coordinate does not change the coefficient equation. Its
complex increment appears explicitly in the derivative at each step. -/
theorem ReplaySolution.step_derivative {D : ReplayInput} (U : ReplaySolution D)
    (i : ℕ) (hi : i < 256) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    HasDerivAt (fun s : ℝ => coeff (segmentExtend (U.trajectory i) s) k)
      (replayIncrement i * (heatSymbol k * coeff (segmentExtend (U.trajectory i) t) k +
        ∑' m : ℤ, coeff (segmentExtend (U.trajectory i) t) (k - m) *
          coeff (segmentExtend (U.trajectory i) t) m)) t :=
  heatMildStep_deriv _ (replayIncrement_nonneg i) (U.mild i hi) t ht k

/-- The endpoint encloses the reconstructed trajectory and distinguishes it from
its reflected continuation in the physical profile. -/
theorem reconstructed_endpoint (D : ReplayInput) :
    ∃ U : ReplaySolution D,
      ‖U.trajectory 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) ∧
      (1320987 / 1000 : ℝ) ≤ ‖U.trajectory 255 1 - conjReflection (U.trajectory 255 1)‖ ∧
      ∃ x : ℝ, (profile (U.trajectory 255 1) x).im ≠ 0 ∧
        profile (U.trajectory 255 1) x ≠ profile (conjReflection (U.trajectory 255 1)) x := by
  obtain ⟨U⟩ := exists_replaySolution D
  have hlocal : ‖U.trajectory 255 1 - D.center 255 1‖ ≤ ((replayRow 255).radius : ℝ) :=
    ((U.trajectory 255 - D.center 255).norm_coe_le_norm 1).trans (U.inBall 255 (by decide))
  have htotal : ‖U.trajectory 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) := by
    calc
      _ ≤ ‖U.trajectory 255 1 - D.center 255 1‖ + ‖D.center 255 1 - endpointCenter‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hlocal D.archiveBound
      _ < _ := by
        have h := Rat.cast_lt (K := ℝ).2 replay_rounded_endpoint
        push_cast at h
        exact h
  refine ⟨U, htotal, paper_endpoint rfl (htotal.le.trans (by norm_num)) ?_⟩
  linarith [archive_observation]

end RadiiPolynomial.Examples.Fourier.ComplexHeat
