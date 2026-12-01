import RadiiPolynomial.Examples.Fourier.ComplexHeat.ReplayDefect
import RadiiPolynomial.Examples.Fourier.ComplexHeat.Reflection

/-!
Takayasu, Lessard, Jaquette and Okamoto, §7.1, Eq. (7.2). Along each of two conjugate complex-time
contours, the example constructs 256 continuous Fourier-coefficient path segments. On each segment
interior the coefficients solve the normalized evolution equation at every integer mode, and
consecutive segments meet exactly. The regenerated upper endpoint lies within 0.022 of the archived
51-mode center. The two endpoints are separated by at least 1320.987 in bilateral Fourier ℓ¹, and
their physical Fourier profiles differ at some spatial point. Each step applies the contraction
mapping theorem on a closed ball of continuous paths, with bounds δ+κ(2P+r)r≤r and 2κ(P+r)<1. The
coefficient space, convolution, diagonal multipliers, reflection and Fourier synthesis are supplied
by the library.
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

/-- Fixed Fourier endpoint of Takayasu–Lessard–Jaquette–Okamoto, §7.1, (7.2).
The two continuous trajectories use 256 normalized local coordinates on the
geometric contour. The statement does not mention the polynomial centers used to obtain the bounds. -/
theorem heat_contour_solution :
    ∃ upper lower : ℕ → Segment State,
      upper 0 0 = initialState ∧ lower 0 0 = initialState ∧
      (∀ i, i + 1 < 256 → upper (i + 1) 0 = upper i 1 ∧ lower (i + 1) 0 = lower i 1) ∧
      (∀ i < 256, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
        HasDerivAt (fun s : ℝ => coeff (segmentExtend (upper i) s) k)
          (normalizedRhs (replayIncrement i) (segmentExtend (upper i) t) k) t ∧
        HasDerivAt (fun s : ℝ => coeff (segmentExtend (lower i) s) k)
          (normalizedRhs (conj (replayIncrement i)) (segmentExtend (lower i) t) k) t) ∧
      ‖upper 255 1 - endpointCenter‖ < (22 / 1000 : ℝ) ∧
      (1320987 / 1000 : ℝ) ≤ ‖upper 255 1 - lower 255 1‖ ∧
      (1668 / 10 : ℝ) < (coeff (upper 255 1) 0).im ∧
      ∃ x : ℝ, (profile (upper 255 1) x).im ≠ 0 ∧ profile (upper 255 1) x ≠ profile (lower 255 1) x := by
  obtain ⟨U, lower, hj, hd, he, hs, hp⟩ := validated_contour_endpoints
  refine ⟨U.trajectory, lower, ?_, ?_, ?_, ?_, he, hs, endpoint_mean_im he, hp⟩
  · simpa [replayStart] using U.joins 0 (by decide)
  · simpa [replayStart] using hj 0 (by decide)
  · intro i hi
    have h0 : i + 1 ≠ 0 := by omega
    exact ⟨by simpa [replayStart, h0] using U.joins (i+1) hi,
      by simpa [replayStart, h0] using hj (i+1) hi⟩
  · intro i hi t ht k
    exact ⟨U.step_derivative i hi t ht k, hd i hi t ht k⟩

end RadiiPolynomial.Examples.Fourier.ComplexHeat
