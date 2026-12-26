import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicReadback
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.L1Periodization
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SpatialTail
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Young

noncomputable section
open MeasureTheory Complex Set
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

theorem cellFrequency_natAbs {d : ℝ} (k : ℤ) :
    |cellFrequency d k| = |cellFrequency d (k.natAbs : ℤ)| := by
  have hk : k = (k.natAbs : ℤ) ∨ k = -(k.natAbs : ℤ) := by omega
  rcases hk with hk|hk
  · exact congrArg (fun j : ℤ => |cellFrequency d j|) hk
  · unfold cellFrequency
    have he : (k : ℝ) = -((k.natAbs : ℤ) : ℝ) := by exact_mod_cast hk
    rw [he,neg_mul,neg_div,abs_neg]

theorem periodicCenterResidual_readback (m : GraphModel) (p : WaveData)
    (hd : 0 < (p.halfWidth : ℝ))
    (hT : m.surfaceTension = (p.surfaceTension : ℝ)) (hc : m.speed = (p.speed : ℝ))
    (hrow : ∀ i, liftMode p i = cellLiftSymbol m p.halfWidth i) (k : ℤ) :
    periodicCenterResidual m p hd k = (finiteResidual p k.natAbs : ℂ) := by
  have hκ : (cellFrequency p.halfWidth k)^2 =
      (cellFrequency p.halfWidth (k.natAbs : ℤ))^2 := by
    rw [← sq_abs (cellFrequency p.halfWidth k), ← sq_abs (cellFrequency p.halfWidth (k.natAbs : ℤ)),
      cellFrequency_natAbs]
  have hSym : whithamSymbol m.surfaceTension (cellFrequency p.halfWidth k) =
      whithamSymbol m.surfaceTension (cellFrequency p.halfWidth (k.natAbs : ℤ)) := by
    have hk : k = (k.natAbs : ℤ) ∨ k = -(k.natAbs : ℤ) := by omega
    rcases hk with hk|hk
    · exact congrArg (fun j : ℤ => whithamSymbol m.surfaceTension (cellFrequency p.halfWidth j)) hk
    · conv_lhs =>
        rw [hk, show cellFrequency p.halfWidth (-(k.natAbs : ℤ)) =
          -cellFrequency p.halfWidth (k.natAbs : ℤ) by unfold cellFrequency; push_cast; ring,
          whithamSymbol_neg]
  unfold periodicCenterResidual
  dsimp only
  rw [center_periodCoeff_readback p hd, square_periodCoeff_readback p hd, hSym, hκ, hT, hc]
  unfold finiteResidual linearRow
  rw [hrow, cellLiftSymbol]
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]

/-- The exact weighted positive-mode sum is the bilateral energy. -/
theorem bilateral_sq_mass {N : ℕ} (r : ℕ → ℝ) (h : ∀ i, N < i → r i = 0) :
    (∑' k : ℤ, (r k.natAbs)^2) =
      ∑ i : Fin (N+1), (WaveData.cosineMultiplicity i.val : ℝ)*(r i.val)^2 := by
  let f : ℕ → ℝ := fun i => (r (i+1))^2
  have hf (i : ℕ) (hi : i ∉ Finset.range N) : f i = 0 := by unfold f; rw [h _ (by simpa using hi),zero_pow (by decide)]
  have hs : Summable f := summable_of_ne_finset_zero hf
  have hab (n : ℕ) : ((n : ℤ)+1).natAbs = n+1 := by
    have hn : (((n : ℤ)+1) : ℤ) = ((n+1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hn,Int.natAbs_natCast]
  have hp : Summable (fun n : ℕ => (r (((n : ℤ)+1).natAbs))^2) := by
    simp_rw [hab]
    exact hs
  have hn : Summable (fun n : ℕ => (r ((-((n : ℤ)+1)).natAbs))^2) := by
    simp_rw [Int.natAbs_neg, hab]
    exact hs
  have he := tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => (r k.natAbs)^2) hp hn
  simp only [Int.natAbs_neg,Int.natAbs_zero,hab] at he
  rw [he]
  have hsum : (∑' i : ℕ, (r (i+1))^2) = ∑ i ∈ Finset.range N, (r (i+1))^2 := tsum_eq_sum hf
  rw [hsum,Fin.sum_univ_succ]
  have heval (i : Fin N) :
      (WaveData.cosineMultiplicity i.succ.val : ℝ)*r i.succ.val ^ 2 =
        2*r (i.val+1)^2 := by simp [WaveData.cosineMultiplicity]
  simp_rw [heval]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => r (j+1)^2)]
  simp [WaveData.cosineMultiplicity]
  ring

theorem periodized_residual_norm_le {d : ℝ} (hd : 0 < d) (N : ℕ)
    {R : ℝ → ℂ} (hR : Integrable R)
    (hP : MemLp (periodize d R) 2 ((volume : Measure ℝ).restrict (Ioo (-d) d)))
    (r : ℕ → ℝ) (hzero : ∀ i, N < i → r i = 0)
    (hcoef : ∀ k : ℤ, 𝓕 R ((k:ℝ)/(2*d)) = (2*d : ℂ)*(r k.natAbs:ℂ))
    {M : ℝ} (hM : (∑ i : Fin (N+1), (WaveData.cosineMultiplicity i.val : ℝ)*(r i.val)^2) ≤ M) :
    lpNorm ((Ioo (-d) d).indicator (periodize d R)) 2 volume ≤ Real.sqrt (2*d*M) := by
  have hp : MemLp ((Ioo (-d) d).indicator (periodize d R)) 2 volume :=
    (memLp_indicator_iff_restrict nullMeasurableSet_Ioo).2 hP
  have heq : (∫ x, ‖((Ioo (-d) d).indicator (periodize d R)) x‖^2) =
      ∫ x in Ioo (-d) d, ‖periodize d R x‖^2 := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ Ioo (-d) d
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have hCoeff (k : ℤ) : periodCoeff hd (periodize d R) k = (r k.natAbs : ℂ) := by
    unfold periodize
    rw [periodCoeff_periodize_L1 hd hR,hcoef k]
    push_cast
    have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp
  have hParse := periodCoeff_abs_square_sum hd hP
  simp_rw [hCoeff,Complex.norm_real,Real.norm_eq_abs,sq_abs,bilateral_sq_mass r hzero] at hParse
  rw [lpNorm_two _ hp.aestronglyMeasurable,heq]
  apply Real.sqrt_le_sqrt
  have hp : 0 < 2*d := by positivity
  have hsol : (∫ x in Ioo (-d) d, ‖periodize d R x‖^2) =
      (2*d)*(∑ i : Fin (N+1), (WaveData.cosineMultiplicity i.val : ℝ)*(r i.val)^2) := by
    rw [hParse, mul_inv_cancel_left₀ hp.ne']
  rw [hsol]
  exact mul_le_mul_of_nonneg_left hM hp.le

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
