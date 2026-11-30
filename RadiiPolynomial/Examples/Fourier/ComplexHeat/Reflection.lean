import RadiiPolynomial.Examples.Fourier.ComplexHeat.Replay

/-!
Reflect the validated segments using the same signed Fourier involution that
supplies the physical observation.
-/

noncomputable section
open scoped unitInterval ComplexConjugate
open Set
open RadiiPolynomial.WeightedLp

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

/-- The raw Fourier derivative for a general complex increment on one step. -/
def normalizedRhs (z : ℂ) (u : State) (k : ℤ) : ℂ :=
  z * (heatSymbol k * coeff u k + ∑' m : ℤ, coeff u (k-m) * coeff u m)

theorem normalizedRhs_reflect (z : ℂ) (u : State) (k : ℤ) :
    normalizedRhs (conj z) (conjReflection u) k = conj (normalizedRhs z u (-k)) := by
  unfold normalizedRhs
  rw [map_mul, map_add, map_mul, Complex.conj_ofReal, coeff_conjReflL]
  have hk : heatSymbol (-k) = heatSymbol k := by simp [heatSymbol]
  rw [hk]
  congr 2
  rw [Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  have h : -(k - -m) = -k - m := by omega
  simp only [Equiv.neg_apply, coeff_conjReflL, neg_neg, map_mul, h]

def reflectSegment (u : Segment State) : Segment State :=
  ⟨fun t => conjReflection (u t), conjReflection.continuous.comp u.continuous⟩

theorem ReplaySolution.reflected_derivative {D : ReplayInput} (U : ReplaySolution D)
    (i : ℕ) (hi : i < 256) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    HasDerivAt (fun s : ℝ => coeff (segmentExtend (reflectSegment (U.trajectory i)) s) k)
      (normalizedRhs (conj (replayIncrement i)) (segmentExtend (reflectSegment (U.trajectory i)) t) k) t := by
  change HasDerivAt (fun s : ℝ => coeff (conjReflection (segmentExtend (U.trajectory i) s)) k)
    (normalizedRhs (conj (replayIncrement i)) (conjReflection (segmentExtend (U.trajectory i) t)) k) t
  rw [normalizedRhs_reflect]
  simp only [coeff_conjReflL]
  exact (Complex.conjLIE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt
    t (U.step_derivative i hi t ht (-k))

theorem ReplaySolution.reflected_joins {D : ReplayInput} (U : ReplaySolution D) (i : ℕ) (hi : i < 256) :
    reflectSegment (U.trajectory i) 0 = replayStart (reflectSegment ∘ U.trajectory) i := by
  change conjReflection (U.trajectory i 0) = _
  rw [U.joins i hi]
  by_cases hz : i = 0
  · simpa [replayStart, hz] using initialData_fixed coeff_initialState
  · simp [replayStart, hz, reflectSegment]

/-- The normalized increments give the specified right-turn point and real endpoint. -/
theorem contour_upper_geometry :
    (128 : ℂ) * replayIncrement 0 = (29 / 4000 : ℝ) * (1 + Complex.I * Real.sqrt 3) ∧
    (128 : ℂ) * replayIncrement 0 + (128 : ℂ) * replayIncrement 128 = (29 / 2000 : ℝ) := by
  constructor <;> apply Complex.ext <;>
    norm_num [replayIncrement, replayLength, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  ring

end RadiiPolynomial.Examples.Fourier.ComplexHeat
