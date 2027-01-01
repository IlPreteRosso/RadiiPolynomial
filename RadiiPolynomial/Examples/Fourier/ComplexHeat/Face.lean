import RadiiPolynomial.Analysis.Calculus.Volterra
import RadiiPolynomial.Examples.Fourier.ComplexHeat.ReplayDefect
import RadiiPolynomial.Examples.Fourier.ComplexHeat.Reflection

/-!
For the heat equation and contours of Takayasu, Lessard, Jaquette and Okamoto, §7.1,
this proof constructs 256 continuous Fourier-coefficient paths per contour. On each segment
interior the coefficients solve the normalized evolution equation at every integer mode, and
consecutive segments meet exactly. The regenerated upper endpoint lies within 0.022 of the archived
51-mode center. The two endpoints are separated by at least 1320.987 in bilateral Fourier ℓ¹, and
their physical Fourier profiles differ at some spatial point. Each step applies the contraction
mapping theorem on a closed ball of continuous paths, with bounds δ+κ(2P+r)r≤r and 2κ(P+r)<1. The
coefficient space, convolution, diagonal multipliers, reflection and Fourier synthesis are supplied
by the library. A Volterra comparison proves uniqueness among trajectories continuous in
bilateral Fourier ℓ¹ with the prescribed initial value, joins and interior rows.
-/

noncomputable section
open scoped ComplexConjugate unitInterval

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

open WeightedLp

/-- The two actual sequences of continuous segments satisfy the respective heat
equations and exact joins. Their endpoint separation is measured in the original
bilateral sum norm and detected by the physical Fourier realization. -/
theorem validated_contour_endpoints :
    ∃ U : ReplaySolution (replayInputOfBounds reconstructed_defect_input),
      ∃ lower : ℕ → Segment State,
        (∀ i < 256, lower i 0 = replayStart lower i) ∧
        (∀ i < 256, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
          HasDerivAt (fun s : ℝ => coeff (segmentExtend (lower i) s) k)
            (normalizedRhs (conj (replayIncrement i)) (segmentExtend (lower i) t) k) t) ∧
        ‖U.trajectory 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) ∧
        (1320987 / 1000 : ℝ) ≤ ‖U.trajectory 255 1 - lower 255 1‖ ∧
        ∃ x : ℝ, (profile (U.trajectory 255 1) x).im ≠ 0 ∧
          profile (U.trajectory 255 1) x ≠ profile (lower 255 1) x := by
  obtain ⟨U, herror, hsep, hpoint⟩ := heat_endpoint_exists
  exact ⟨U, reflectSegment ∘ U.trajectory, U.reflected_joins, U.reflected_derivative,
    herror, hsep, hpoint⟩

theorem archived_center_mean_im :
    (coeff endpointCenter 0).im = (5869644275589081 / 35184372088832 : ℝ) := by
  have h : (endpointRow 0).2 = (5869644275589081 / 35184372088832 : ℚ) := by decide +kernel
  rw [coeff_endpointCenter]
  simp [Complex.mul_im, h]

theorem endpoint_mean_im {a : State} (h : ‖a - endpointCenter‖ < (22/1000 : ℝ)) :
    (1668 / 10 : ℝ) < (coeff a 0).im := by
  have hcoeff : ‖coeff (a - endpointCenter) 0‖ ≤ ‖a - endpointCenter‖ := by
    simpa only [WeightedScalar.fiberTrivialization_weight, inv_one, one_mul] using
      norm_coeff_le (a - endpointCenter) (0 : ℤ)
  have ha := (Complex.abs_im_le_norm (coeff (a - endpointCenter) 0)).trans_lt (hcoeff.trans_lt h)
  rw [coeff_sub, Pi.sub_apply, Complex.sub_im, archived_center_mean_im] at ha
  linarith [(neg_le_abs _).trans_lt ha]

/-- The interior equation at each Fourier mode of a continuous segment. -/
def Rows (z : ℂ) (u : Segment State) : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
    HasDerivAt (fun s : ℝ => coeff (segmentExtend u s) k)
      (normalizedRhs z (segmentExtend u t) k) t

/-- For a direction with nonnegative real part, the initial value and interior rows
are equivalent to the mild equation. The forward direction uses the zero-defect estimate. -/
theorem rows_iff_mild (z : ℂ) (hz : 0 ≤ z.re) (a : State) (u : Segment State) :
    u 0 = a ∧ Rows z u ↔
      mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a u = u := by
  constructor
  · rintro ⟨h, hu⟩
    have hr := norm_heatMild_residual_le z hz a u 0 (fun t ht k => by
      refine (hu t ht k).congr_deriv ?_
      rw [normalizedRhs, coeff_heatBilinear,
        show segmentExtend (0 : Segment State) t = 0 from rfl,
        coeff_zero, Pi.zero_apply]
      ring)
    rw [h, sub_self, norm_zero, norm_zero, add_zero] at hr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hr)
  · intro h
    refine ⟨?_, heatMildStep_deriv z hz h⟩
    calc
      u 0 = mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz)
          (heatBilinear z) a u 0 := by rw [h]
      _ = a := by rw [mildMap_at_start, heatSemigroup_at_zero]; rfl

/-- Compare paths continuous in bilateral Fourier ℓ¹, with the prescribed start,
joins and interior equations. Entries at indices i ≥ 256 are unrestricted. -/
def Follows (z : ℕ → ℂ) (u : ℕ → Segment State) : Prop :=
  u 0 0 = initialState ∧ (∀ i, i + 1 < 256 → u (i+1) 0 = u i 1) ∧
    ∀ i < 256, Rows (z i) (u i)

/-- Equal starts and common Fourier equations determine a whole segment. -/
theorem unique_step {z : ℂ} (hz : 0 ≤ z.re) {u v : Segment State}
    (hu : Rows z u) (hv : Rows z v) (ha : u 0 = v 0) : u = v := by
  have h₁ := (rows_iff_mild z hz (v 0) u).mp ⟨ha, hu⟩
  have h₂ := (rows_iff_mild z hz (v 0) v).mp ⟨rfl, hv⟩
  have e : u - v = volterraMap (heatSemigroup z hz) (continuous_heatSemigroup z hz)
      (quadraticPath (heatBilinear z) u - quadraticPath (heatBilinear z) v) := by
    rw [volterraMap_sub]
    exact (congrArg₂ (· - ·) h₁ h₂).symm.trans (by unfold mildMap; abel)
  have h := eqOn_of_quadratic_volterra_sub (T := 1) (heatSemigroup z hz)
    (fun r _ => norm_heatSemigroup_le z hz r) (heatBilinear z)
    (continuous_segmentExtend u).continuousOn (continuous_segmentExtend v).continuousOn (fun t ht => by
      change segmentExtend (u - v) t = _
      rw [e, segmentExtend, Set.projIcc_of_mem zero_le_one ht]
      rfl)
  apply ContinuousMap.ext
  intro t
  simpa only [segmentExtend, Set.projIcc_of_mem zero_le_one t.property] using h t.property

/-- The segment comparison propagates across each join up to index 255. -/
theorem unique_active {z : ℕ → ℂ} {u v : ℕ → Segment State}
    (hz : ∀ i < 256, 0 ≤ (z i).re) (hu : Follows z u) (hv : Follows z v) :
    ∀ i < 256, u i = v i := by
  intro i hi
  induction i with
  | zero =>
    exact unique_step (hz _ hi) (hu.2.2 _ hi) (hv.2.2 _ hi) (hu.1.trans hv.1.symm)
  | succ i ih =>
    apply unique_step (hz _ hi) (hu.2.2 _ hi) (hv.2.2 _ hi)
    rw [hu.2.1 i hi, hv.2.1 i hi, ih (by omega)]

/-- For the problem of Takayasu–Lessard–Jaquette–Okamoto, §7.1, we prove endpoint
bounds, physical separation and uniqueness on each given contour. Every trajectory
continuous in bilateral Fourier ℓ¹ with the same start, joins and interior equations
agrees on the 256 active segments of that contour. -/
theorem heat_contour_solution :
    ∃ upper lower : ℕ → Segment State,
      Follows replayIncrement upper ∧ Follows (fun i => conj (replayIncrement i)) lower ∧
      (∀ w, Follows replayIncrement w → ∀ i < 256, w i = upper i) ∧
      (∀ w, Follows (fun i => conj (replayIncrement i)) w → ∀ i < 256, w i = lower i) ∧
      ‖upper 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) ∧
      (1320987 / 1000 : ℝ) ≤ ‖upper 255 1 - lower 255 1‖ ∧
      (1668 / 10 : ℝ) < (coeff (upper 255 1) 0).im ∧
      ∃ x : ℝ, (profile (upper 255 1) x).im ≠ 0 ∧
        profile (upper 255 1) x ≠ profile (lower 255 1) x := by
  obtain ⟨U, lower, hj, hd, he, hs, hp⟩ := validated_contour_endpoints
  have hu : Follows replayIncrement U.trajectory := by
    refine ⟨?_, ?_, U.step_derivative⟩
    · simpa [replayStart] using U.joins 0 (by decide)
    · intro i hi
      have h0 : i + 1 ≠ 0 := by omega
      simpa [replayStart, h0] using U.joins (i+1) hi
  have hv : Follows (fun i => conj (replayIncrement i)) lower := by
    refine ⟨?_, ?_, hd⟩
    · simpa [replayStart] using hj 0 (by decide)
    · intro i hi
      have h0 : i + 1 ≠ 0 := by omega
      simpa [replayStart, h0] using hj (i+1) hi
  exact ⟨U.trajectory, lower, hu, hv,
    fun _ hw => unique_active (fun i _ => replayIncrement_nonneg i) hw hu,
    fun _ hw => unique_active (fun i _ => by rw [Complex.conj_re]; exact replayIncrement_nonneg i)
      hw hv, he, hs, endpoint_mean_im he, hp⟩

end RadiiPolynomial.Examples.Fourier.ComplexHeat
