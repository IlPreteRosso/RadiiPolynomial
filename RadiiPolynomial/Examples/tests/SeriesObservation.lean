import RadiiPolynomial.Applications.Algebra.SquareRoot
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Integral
import RadiiPolynomial.Analysis.SequenceSpace.CrossGeometry.Legendre
import RadiiPolynomial.Analysis.SequenceSpace.Fourier.DerivativeRows

/-! Positive and negative controls for interval observations and their domains. -/

noncomputable section
namespace RadiiPolynomial.Tests.SeriesObservation

open Legendre

/-- The cutoff counts stored entries, including the constant once. -/
theorem first_cutoffs :
    ChebyshevIntegral.tailConstant 0 = 2 ∧
    ChebyshevIntegral.tailConstant 1 = 2/3 ∧
    ChebyshevIntegral.tailConstant 5 = 2/35 ∧
    ChebyshevIntegral.tailConstant 6 = 2/35 := by
  norm_num [ChebyshevIntegral.tailConstant, ChebyshevIntegral.firstEven]

/-- A smaller uniform price cannot cover all tails starting at the first odd mode. -/
theorem too_small :
    ¬ ∀ (a : ℕ → ℝ) (m : ℝ), HasSum (fun n => |a (n+1)|) m →
      |(∫ x in (-1 : ℝ)..1, SeriesIntegral.read ChebyshevIntegral.mode a x) -
        ∑ i ∈ Finset.range 1, a i * ChebyshevIntegral.moment i| ≤ m * (1/2) := by
  rw [← ChebyshevIntegral.error_le_iff, first_cutoffs.2.1]
  norm_num

private theorem atom_contract (f : Series ℝ unitWeight →A[ℝ] ℂ) (k : ℕ) :
    ‖f (Series.atom k)‖ ≤ 1 := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖f.toContinuousLinearMap‖ h
  have hb := f.toContinuousLinearMap.le_opNorm ((Series.atom k) ^ (n+1))
  rw [ContinuousAlgHom.coe_toContinuousLinearMap, map_pow, norm_pow] at hb
  have hp : ‖(Series.atom k : Series ℝ unitWeight) ^ (n+1)‖ ≤ 1 := by
    clear hb hn
    induction n with
    | zero => rw [pow_one, Series.norm_atom_eq]
    | succ n ih =>
      rw [pow_succ]
      refine (norm_mul_le _ _).trans ?_
      rw [Series.norm_atom_eq, show unitWeight k = 1 from rfl, mul_one]
      exact ih
  exact hn.not_ge ((pow_le_pow_right₀ h.le (Nat.le_succ n)).trans
    (hb.trans (mul_le_of_le_one_right (norm_nonneg _) hp)))

/-- A norm-one candidate need not define any continuous character. -/
theorem imaginary_obstruction :
    ‖Complex.I‖ = 1 ∧ ¬ ∃ f : Series ℝ unitWeight →A[ℝ] ℂ, f (Series.atom 1) = Complex.I := by
  refine ⟨Complex.norm_I, ?_⟩
  rintro ⟨f, h⟩
  have e := Series.map_atom f 2
  rw [h, evalRecurrence, evalRecurrence, evalRecurrence, Complex.I_mul_I] at e
  simp only [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul] at e
  norm_num at e
  have he : f (Series.atom 2) = (-2 : ℂ) := by rw [e]
  have hb := atom_contract f 2
  rw [he, norm_neg, show (2 : ℂ) = ↑(2 : ℝ) by norm_num, Complex.norm_real] at hb
  norm_num at hb

/-- The generator test accepts the coordinate on the closed interval. -/
theorem real_generator (t : ℝ) (ht : |t| ≤ 1) :
    ∃! f : Series ℝ unitWeight →A[ℝ] ℝ,
      f (Series.atom 1) = t ∧ ∀ x, ‖f x‖ ≤ 1 * ‖x‖ := by
  rw [Series.admits_iff]
  intro n
  simpa only [Real.norm_eq_abs, one_mul, unitWeight] using evalRecurrence_abs_le_one ht n

/-- Matching geometric weights give an injective map with norm exactly one. -/
theorem geometric (ν : PosReal) [Fact (1 ≤ (ν : ℝ))] :
    ∃ f : Series ℝ (fun n : ℕ => (ν : ℝ)^n) →L[ℝ] l1Chebyshev.symmetricSubalgebra ν,
      Function.Injective f ∧ ‖f‖ = 1 := by
  let w (n : ℕ) := (ν : ℝ)^n
  let : WeightFloor w := ⟨1, zero_lt_one, fun _ => one_le_pow₀ Fact.out⟩
  let : GauntWeight w := GauntWeight.of_degree_bound (fun _ _ _ h =>
    (pow_le_pow_right₀ (Fact.out : 1 ≤ (ν : ℝ)) h).trans_eq (pow_add _ _ _))
  have h : ∀ n, (ν : ℝ)^n ≤ w n := fun _ => le_rfl
  exact ⟨(CrossGeometry.legendreToChebyshev ν h).toContinuousLinearMap,
    CrossGeometry.legendreToChebyshev_injective ν h,
    CrossGeometry.norm_legendreToChebyshev ν h (pow_zero _)⟩

/-- With forcing concentrated at zero, the nonzero equations all hold
for the zero profile but the derivative cannot equal the unadjusted forcing. -/
theorem missing_mean (t : ℝ) :
    (∀ n : ℤ, n ≠ 0 → Fourier.derivCoeff 0 n = (Pi.single 0 1 : ℤ → ℂ) n) ∧
    ¬ HasDerivAt (Fourier.realRealization 0)
      (Fourier.realRealization (Pi.single 0 1) t) t := by
  have rows (n : ℤ) (hn : n ≠ 0) :
      Fourier.derivCoeff 0 n = (Pi.single 0 1 : ℤ → ℂ) n := by
    simp [Fourier.derivCoeff, hn]
  refine ⟨rows, fun h => ?_⟩
  have hd := Fourier.hasDerivAt_realRealization_of_nonzero_modes (a := 0)
    (Fourier.summable_norm_single 0 1) rows t
  have he := hd.unique h
  simp at he

open ChebyshevIntegral in
/-- At cutoff one the tail T₁ − T₂ has zero signed coefficient sum but integral 2/3.
Even a zero bound on the absolute value of the signed sum cannot replace absolute mass. -/
theorem signed_tail_control :
    ∃ a : ℕ → ℝ, (∀ i ≥ 3, a i = 0) ∧
      HasSum (fun n => a (n+1)) 0 ∧
      (∫ x in (-1 : ℝ)..1, SeriesIntegral.read mode a x) -
        (∑ i ∈ Finset.range 1, a i * moment i) = 2 / 3 := by
  let a := fun i : ℕ => (if i = 1 then (1 : ℝ) else 0) - (if i = 2 then 1 else 0)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i hi
    simp [a, show i ≠ 1 by omega, show i ≠ 2 by omega]
  · simpa [a, show (2 : ℕ) = 1 + 1 from rfl] using
      (hasSum_ite_eq 0 (1 : ℝ)).sub (hasSum_ite_eq 1 (1 : ℝ))
  have he : SeriesIntegral.read mode a = fun x => mode 1 x - mode 2 x := by
    funext x
    have h (i : ℕ) : HasSum (fun n : ℕ => (if n = i then (1 : ℝ) else 0) * mode n x)
        (mode i x) := by
      convert hasSum_ite_eq i (mode i x) using 1
      funext n
      by_cases h : n = i <;> simp [h]
    simpa only [SeriesIntegral.read, a, sub_mul] using ((h 1).sub (h 2)).tsum_eq
  have hi (i : ℕ) : IntervalIntegrable (mode i) MeasureTheory.volume (-1) 1 :=
    (Polynomial.continuous _).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_sub (hi 1) (hi 2), integral_mode, integral_mode]
  norm_num [a]

/-- A unit source weight cannot promise contractivity at every target radius.
For `ν > 2` even the contribution of the positive shift alone exceeds one. -/
theorem mismatched_weights (ν : PosReal) [Fact (1 ≤ (ν : ℝ))] (hν : 2 < (ν : ℝ)) :
    ¬ ∃ f : Series ℝ unitWeight →L[ℝ] l1Chebyshev.symmetricSubalgebra ν,
      f (Series.atom 1) = CrossGeometry.joukowskiGenSymm ν ∧ ‖f‖ ≤ 1 := by
  rintro ⟨f, he, hf⟩
  have hu := f.le_opNorm (Series.atom 1)
  rw [he, Series.norm_atom_eq, show unitWeight 1 = 1 from rfl, mul_one] at hu
  have hl := lpOneAlg.norm_apply_le_norm (CrossGeometry.joukowskiGen ν) ((1 : ℕ) : ℤ)
  rw [norm_fiber_natCast] at hl
  have h := hl.trans (hu.trans hf)
  norm_num [CrossGeometry.joukowskiGen, l1Chebyshev.toSeq_smul,
    l1Chebyshev.toSeq_add, l1Chebyshev.toSeq_single] at h
  linarith

/-- Squaring is injective at the tangent radius. Every larger radius already
admits opposite nonzero roots over the reals. -/
theorem tangent_radius (t : ℝ) (ht : 0 ≤ t) :
    Set.InjOn (fun x : ℝ => x * x) (Metric.closedBall t t) ∧
      ∀ r > t, ¬ Set.InjOn (fun x : ℝ => x * x) (Metric.closedBall t r) := by
  refine ⟨fun x hx y hy => SquareRoot.eq_of_center_gap t x y t t (by simp) hx hy, ?_⟩
  intro r hr h
  have pos : r - t ∈ Metric.closedBall t r := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith
  have neg : -(r - t) ∈ Metric.closedBall t r := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith
  have := h pos neg (by dsimp; ring)
  linarith

end RadiiPolynomial.Tests.SeriesObservation
