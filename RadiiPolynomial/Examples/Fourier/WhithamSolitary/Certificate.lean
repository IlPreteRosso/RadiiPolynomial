import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Numbers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Cadiot, arXiv:2403.18718v3, §3.1, Proposition 3.1, Theorems 4.7–4.8.
The trace correction acts on the finite cosine table. The physical observation uses the continuous Fourier carrier.
-/

open MeasureTheory
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

section Trace

variable {N : ℕ} {a b D W : Fin (N + 1) → ℝ}

/-- The finite observation associated with a row of a coefficient matrix. -/
def observe (v W : Fin (N + 1) → ℝ) : ℝ := ∑ n, v n * W n

/-- Endpoint value row in bilateral cosine storage, with the mean counted once. -/
def traceValue (n : Fin (N + 1)) : ℝ :=
  (if n.val = 0 then 1 else 2) * (-1) ^ n.val

/-- Endpoint second-derivative row with the factor `-(π/d)^2` removed. -/
def traceSecond (n : Fin (N + 1)) : ℝ := traceValue n * (n.val : ℝ) ^ 2

/-- The cosine table on the period cell. Its real-line injection restricts this function to
the cell and extends by zero. -/
def cosineTable (d : ℝ) (W : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ n, (if n.val = 0 then 1 else 2) * W n * Real.cos (n.val * Real.pi / d * x)

/-- At the center, the cosine observation uses the exact bilateral unit masses. -/
theorem cosine_center (d : ℝ) (W : Fin (N + 1) → ℝ) :
    cosineTable d W 0 = observe (fun n => if n.val = 0 then 1 else 2) W := by
  simp [cosineTable, observe]

/-- At the period boundary, evaluation is the signed trace row. -/
theorem cosine_boundary {d : ℝ} (hd : d ≠ 0) (W : Fin (N + 1) → ℝ) :
    cosineTable d W d = observe traceValue W := by
  unfold cosineTable observe
  apply Finset.sum_congr rfl
  intro n _
  rw [div_mul_cancel₀ _ hd, Real.cos_nat_mul_pi]
  unfold traceValue
  ring

/-- The derivative on the interior of the cosine cell, before zero extension. -/
def cosineSlope (d : ℝ) (W : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ n, -((if n.val = 0 then 1 else 2) * W n * (n.val * Real.pi / d)) *
    Real.sin (n.val * Real.pi / d * x)

theorem cosine_derivative (d : ℝ) (W : Fin (N + 1) → ℝ) (x : ℝ) :
    HasDerivAt (cosineTable d W) (cosineSlope d W x) x := by
  unfold cosineTable cosineSlope
  apply HasDerivAt.fun_sum
  intro n _
  have h := ((hasDerivAt_id x).const_mul ((n.val : ℝ) * Real.pi / d)).cos.const_mul
    ((if n.val = 0 then 1 else 2) * W n)
  simp only [id_eq, mul_one] at h
  convert h using 1
  ring

/-- The second trace row evaluates the actual second derivative of the finite cosine table. -/
theorem cosine_second_trace {d : ℝ} (hd : d ≠ 0) (W : Fin (N + 1) → ℝ) :
    HasDerivAt (deriv (cosineTable d W)) (-(Real.pi / d)^2 * observe traceSecond W) d := by
  have hderiv : deriv (cosineTable d W) = cosineSlope d W :=
    funext fun x => (cosine_derivative d W x).deriv
  rw [hderiv]
  unfold cosineSlope observe
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro n _
  have h := ((hasDerivAt_id d).const_mul ((n.val : ℝ) * Real.pi / d)).sin.const_mul
    (-((if n.val = 0 then 1 else 2) * W n * (n.val * Real.pi / d)))
  simp only [id_eq, mul_one, div_mul_cancel₀ _ hd, Real.cos_nat_mul_pi] at h
  convert h using 1
  unfold traceSecond traceValue
  ring

/-- Finite-domain injection of Eq. (16), using symmetric cosine storage. -/
def zeroExtension (d : ℝ) (W : Fin (N + 1) → ℝ) : ℝ → ℝ :=
  (Set.Ioo (-d) d).indicator (cosineTable d W)

theorem zeroExtension_center {d : ℝ} (hd : 0 < d) (W : Fin (N + 1) → ℝ) :
    zeroExtension d W 0 = observe (fun n => if n.val = 0 then 1 else 2) W := by
  rw [zeroExtension, Set.indicator_of_mem (show 0 ∈ Set.Ioo (-d) d from ⟨neg_lt_zero.mpr hd, hd⟩)]
  exact cosine_center d W

end Trace

/-- Cauchy–Schwarz in the continuous-frequency carrier. It bounds the physical
inverse transform of a graph-state error, uniformly in the spatial point. -/
theorem inverseFourier_error {g k : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hk : MemLp k 2 volume) (x : ℝ) :
    ‖𝓕⁻ (fun ξ => g ξ * k ξ) x‖ ≤
      (∫ ξ, ‖g ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫ ξ, ‖k ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Real.fourierInv_eq_fourier_neg]
  have hFourier := VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar volume (innerₗ ℝ) (fun ξ : ℝ => g ξ * k ξ) (-x)
  refine hFourier.trans ?_
  simp_rw [norm_mul]
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  exact integral_mul_norm_le_Lp_mul_Lq hconj (by simpa using hg) (by simpa using hk)

/-- Take any real graph weight with the stated uniform lower bound; its reciprocal
satisfies the integrability and numerical bound for physical observation. -/
theorem reciprocalWeight {w : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ) (hw : Measurable w)
    (hgap : ∀ ξ, σ * (1 + ξ ^ 2) ≤ w ξ) :
    MemLp (fun ξ => (↑((w ξ)⁻¹) : ℂ)) 2 volume ∧
      (∫ ξ, ‖(↑((w ξ)⁻¹) : ℂ)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 / σ := by
  let K := fun ξ => (↑((w ξ)⁻¹) : ℂ)
  have hm : AEStronglyMeasurable K := (Complex.continuous_ofReal.measurable.comp hw.inv).aestronglyMeasurable
  have hbase : Integrable (fun ξ : ℝ => σ⁻¹ ^ 2 * (1 + ξ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hpoint (ξ : ℝ) : ‖K ξ‖ ^ 2 ≤ σ⁻¹ ^ 2 * (1 + ξ ^ 2)⁻¹ := by
    have hξ : 1 ≤ 1 + ξ ^ 2 := le_add_of_nonneg_right (sq_nonneg ξ)
    have hξp : 0 < 1 + ξ ^ 2 := by positivity
    have hwpos : 0 < w ξ := lt_of_lt_of_le (mul_pos hσ hξp) (hgap ξ)
    have ha : (w ξ)⁻¹ ≤ σ⁻¹ * (1 + ξ ^ 2)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos hσ hξp) (hgap ξ)
    have hb : (1 + ξ ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ zero_lt_one hξ
    have hb0 : 0 ≤ (1 + ξ ^ 2)⁻¹ := by positivity
    rw [show ‖K ξ‖ = (w ξ)⁻¹ by simp [K, abs_of_pos hwpos]]
    calc
      (w ξ)⁻¹ ^ 2 ≤ (σ⁻¹ * (1 + ξ ^ 2)⁻¹) ^ 2 := by
        gcongr
      _ ≤ σ⁻¹ ^ 2 * (1 + ξ ^ 2)⁻¹ := by
        rw [mul_pow]
        gcongr
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have hi : Integrable (fun ξ : ℝ => ‖K ξ‖ ^ 2) :=
    hbase.mono' (hm.norm.pow 2) (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpoint ξ)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hi, ?_⟩
  have hI := integral_mono hi hbase hpoint
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hI
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have hx : σ⁻¹ ^ 2 * Real.pi ≤ (2 / σ) ^ 2 := by
      rw [div_eq_mul_inv, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg σ⁻¹) (sub_nonneg.mpr Real.pi_lt_four.le)]
    exact hI.trans hx

/-- Evaluate a continuous Fourier error using its weighted L² norm. The underlying
weight in Cadiot is `|m_T(2πξ)-c| * (1+ν(2πξ)^2)`. -/
theorem weightedFourier_error {f : ℝ → ℂ} {w : ℝ → ℝ} {σ r : ℝ}
    (hσ : 0 < σ) (hw : Measurable w)
    (hgap : ∀ ξ, σ * (1 + ξ ^ 2) ≤ w ξ)
    (hf : MemLp (fun ξ => (w ξ : ℂ) * f ξ) 2 volume)
    (hr : (∫ ξ, ‖(w ξ : ℂ) * f ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ r)
    (x : ℝ) : ‖𝓕⁻ f x‖ ≤ (2 / σ) * r := by
  have h := reciprocalWeight hσ hw hgap
  have hrewrite : (fun ξ => ((w ξ : ℂ) * f ξ) * (↑((w ξ)⁻¹) : ℂ)) = f := by
    funext ξ
    have hp : 0 < w ξ := lt_of_lt_of_le (mul_pos hσ (by positivity)) (hgap ξ)
    have hn : (w ξ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [Complex.ofReal_inv, mul_comm (↑(w ξ) : ℂ), mul_assoc, mul_inv_cancel₀ hn, mul_one]
  have hobs := inverseFourier_error hf h.1 x
  rw [hrewrite] at hobs
  have hnorm : 0 ≤ (∫ ξ, ‖(w ξ : ℂ) * f ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    positivity
  exact hobs.trans ((mul_le_mul_of_nonneg_left h.2 hnorm).trans
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (mul_comm _ _)))

/-- The multiplier gap from §2 controls the observation weight after the Sobolev lift. -/
theorem graphWeight_lower {symbol : ℝ → ℝ} {c σ ν : ℝ}
    (hσ : 0 ≤ σ) (hgap : ∀ q, σ ≤ |symbol q - c|)
    (hν : 1 ≤ ν * (2 * Real.pi)^2) (ξ : ℝ) :
    σ * (1 + ξ ^ 2) ≤ |symbol (2 * Real.pi * ξ) - c| *
      (1 + ν * (2 * Real.pi * ξ)^2) := by
  have hscale : 1 + ξ ^ 2 ≤ 1 + ν * (2 * Real.pi * ξ)^2 := by
    have h := mul_le_mul_of_nonneg_right hν (sq_nonneg ξ)
    rw [one_mul] at h
    rw [mul_pow, ← mul_assoc]
    linarith
  exact (mul_le_mul_of_nonneg_left hscale hσ).trans
    (mul_le_mul_of_nonneg_right (hgap _) ((by positivity : 0 ≤ 1 + ξ ^ 2).trans hscale))

/-- The two regularity parameters in the tested existence proofs satisfy the weight condition. -/
theorem graphWeight_scales :
    1 ≤ (4 / Real.pi ^ 2) * (2 * Real.pi)^2 ∧ 1 ≤ 3 * (2 * Real.pi)^2 := by
  constructor
  · have h : Real.pi ^ 2 ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    field_simp
    nlinarith [sq_nonneg Real.pi]
  · nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

/-! ### Exact projection of the archived cosine tables -/

namespace WaveData

def cosineMultiplicity (n : ℕ) : ℚ := if n = 0 then 1 else 2

def rowValue (n : ℕ) : ℚ := cosineMultiplicity n * (-1)^n

def rowSecond (n : ℕ) : ℚ := rowValue n * (n : ℚ)^2

def diagonal (n : ℕ) : ℚ := ((n : ℚ) + 1)^4

def rawCoeff (p : WaveData) (n : Fin (p.order + 1)) : ℚ := p.raw[n.val]?.getD 0

def moment (p : WaveData) (g : ℕ → ℚ) (w : Fin (p.order + 1) → ℚ) : ℚ :=
  ∑ n, g n.val * w n

def gramDet (p : WaveData) : ℚ :=
  let Da := fun n : Fin (p.order + 1) => diagonal n * rowValue n
  let Db := fun n : Fin (p.order + 1) => diagonal n * rowSecond n
  p.moment rowValue Da * p.moment rowSecond Db - (p.moment rowValue Db)^2

/-- The projection diagonal and Gram solve used in the author's code. -/
def projected (p : WaveData) : Fin (p.order + 1) → ℚ :=
  let Da := fun n : Fin (p.order + 1) => diagonal n * rowValue n
  let Db := fun n : Fin (p.order + 1) => diagonal n * rowSecond n
  let g00 := p.moment rowValue Da
  let g02 := p.moment rowValue Db
  let g22 := p.moment rowSecond Db
  let t0 := p.moment rowValue p.rawCoeff
  let t2 := p.moment rowSecond p.rawCoeff
  let det := p.gramDet
  let x := (g22 * t0 - g02 * t2) / det
  let y := (g00 * t2 - g02 * t0) / det
  fun n => p.rawCoeff n - Da n * x - Db n * y

def projectionChecks (p : WaveData) : Prop :=
  p.raw.size = p.order + 1 ∧ p.gramDet ≠ 0 ∧
    p.moment rowValue p.projected = 0 ∧ p.moment rowSecond p.projected = 0

instance (p : WaveData) : Decidable p.projectionChecks := by
  unfold projectionChecks
  infer_instance

/-- The corrected coefficients are treated as a cosine table on the fixed period cell. -/
def center (p : WaveData) : ℝ → ℝ :=
  zeroExtension p.halfWidth (fun n => (p.projected n : ℝ))

theorem center_value (p : WaveData) (hd : 0 < p.halfWidth) :
    p.center 0 = (p.moment cosineMultiplicity p.projected : ℝ) := by
  rw [center, zeroExtension_center (by exact_mod_cast hd)]
  simp only [moment, observe, Rat.cast_sum, Rat.cast_mul, cosineMultiplicity]
  congr 1
  funext n
  split_ifs <;> norm_num

theorem projected_traces (p : WaveData) (h : p.projectionChecks) :
    observe (N := p.order) traceValue (fun n => (p.projected n : ℝ)) = 0 ∧
    observe (N := p.order) traceSecond (fun n => (p.projected n : ℝ)) = 0 := by
  obtain ⟨-, -, hz, hz₂⟩ := h
  constructor
  · have hh := congrArg (fun a : ℚ => (a : ℝ)) hz
    simpa [moment, observe, Rat.cast_sum, rowValue, traceValue, cosineMultiplicity,
      apply_ite, Rat.cast_ofNat] using hh
  · have hh := congrArg (fun a : ℚ => (a : ℝ)) hz₂
    simpa [moment, observe, Rat.cast_sum, rowSecond, rowValue, traceSecond, traceValue,
      cosineMultiplicity, apply_ite, Rat.cast_ofNat] using hh

end WaveData

set_option maxRecDepth 4000 in
theorem archive_projectionChecks :
    gravity.projectionChecks ∧ capillary.projectionChecks := by
  native_decide

set_option maxRecDepth 4000 in
theorem gravityCenter_bound : (159 / 1000 : ℝ) < gravity.center 0 := by
  have h : (159 / 1000 : ℚ) < gravity.moment WaveData.cosineMultiplicity gravity.projected := by
    native_decide
  rw [gravity.center_value (by decide)]
  rw [← Rat.cast_ofNat (α := ℝ) 159, ← Rat.cast_ofNat (α := ℝ) 1000, ← Rat.cast_div]
  exact Rat.cast_lt.2 h

set_option maxRecDepth 4000 in
theorem capillaryCenter_bound : capillary.center 0 < (-311 / 1000 : ℝ) := by
  have h : capillary.moment WaveData.cosineMultiplicity capillary.projected < (-311 / 1000 : ℚ) := by
    native_decide
  rw [capillary.center_value (by decide)]
  rw [← Rat.cast_ofNat (α := ℝ) 311, ← Rat.cast_neg, ← Rat.cast_ofNat (α := ℝ) 1000, ← Rat.cast_div]
  exact Rat.cast_lt.2 h

/-! ### Actual real-line multiplier estimates -/

/-- The Whitham multiplier with its value at zero. -/
def whithamSymbol (T q : ℝ) : ℝ :=
  if q = 0 then 1 else Real.sqrt (Real.tanh q / q * (1 + T * q^2))

theorem whithamSymbol_neg (T q : ℝ) : whithamSymbol T (-q) = whithamSymbol T q := by
  simp [whithamSymbol, Real.tanh_neg, neg_div_neg_eq]

theorem whithamSymbol_measurable (T : ℝ) : Measurable (whithamSymbol T) := by
  change Measurable (({0} : Set ℝ).piecewise (fun _ => 1)
    (fun q => Real.sqrt (Real.tanh q / q * (1 + T * q^2))))
  apply Measurable.piecewise (measurableSet_singleton _)
  · exact measurable_const
  · simp only [Real.tanh_eq_sinh_div_cosh]
    fun_prop

theorem tanh_enclosure {q : ℝ} (hq : 0 ≤ q) :
    q / (1 + q^2) ≤ Real.tanh q ∧ Real.tanh q ≤ q := by
  have mul_cosh_ge_sinh : 0 ≤ q * Real.cosh q - Real.sinh q := by
    let f := fun x : ℝ => x * Real.cosh x - Real.sinh x
    have D (x : ℝ) : HasDerivAt f (x * Real.sinh x) x := by
      convert (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)) using 1
      all_goals first | rfl | simp [id_eq]
    have mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (D x).continuousAt.continuousWithinAt)
        (fun x _ => (D x).differentiableAt.differentiableWithinAt) (fun x hx => by
          rw [(D x).deriv]
          rw [interior_Ici, Set.mem_Ioi] at hx
          exact mul_nonneg hx.le (Real.sinh_nonneg_iff.2 hx.le))
    simpa [f] using mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hq hq
  have sinh_ge : 0 ≤ (1+q^2) * Real.sinh q - q * Real.cosh q := by
    let f := fun x : ℝ => (1+x^2) * Real.sinh x - x * Real.cosh x
    have D (x : ℝ) : HasDerivAt f (x * Real.sinh x + x^2 * Real.cosh x) x := by
      convert ((((hasDerivAt_id x).pow 2).const_add 1).mul (Real.hasDerivAt_sinh x)).sub
        ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)) using 1
      · rfl
      · simp; ring
    have mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (D x).continuousAt.continuousWithinAt)
        (fun x _ => (D x).differentiableAt.differentiableWithinAt) (fun x hx => by
          rw [(D x).deriv]
          rw [interior_Ici, Set.mem_Ioi] at hx
          exact add_nonneg (mul_nonneg hx.le (Real.sinh_nonneg_iff.2 hx.le))
            (mul_nonneg (sq_nonneg x) (Real.cosh_pos x).le))
    simpa [f] using mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hq hq
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos q
  constructor
  · rw [div_le_div_iff₀ (by positivity : 0 < 1 + q^2) hc]
    linarith
  · exact (div_le_iff₀ hc).2 (by linarith)

theorem gravity_symbol_le (q : ℝ) : whithamSymbol 0 q ≤ 1 := by
  suffices h : ∀ q : ℝ, 0 ≤ q → whithamSymbol 0 q ≤ 1 by
    rcases le_total 0 q with hq | hq
    · exact h q hq
    · simpa only [whithamSymbol_neg] using h (-q) (neg_nonneg.2 hq)
  intro x hx
  by_cases hz : x = 0
  · simp [whithamSymbol, hz]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  simp only [whithamSymbol, ite_eq_right hz, zero_mul, add_zero, mul_one]
  have h : Real.tanh x / x ≤ 1 := (div_le_iff₀ hp).2 (by simpa using (tanh_enclosure hx).2)
  simpa using Real.sqrt_le_sqrt h

theorem capillary_symbol_ge (q : ℝ) : 1 ≤ whithamSymbol 3 q := by
  suffices h : ∀ q : ℝ, 0 ≤ q → 1 ≤ whithamSymbol 3 q by
    rcases le_total 0 q with hq | hq
    · exact h q hq
    · simpa only [whithamSymbol_neg] using h (-q) (neg_nonneg.2 hq)
  intro x hx
  by_cases hz : x = 0
  · simp [whithamSymbol, hz]
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hratio : 1 / (1+x^2) ≤ Real.tanh x / x := by
    rw [le_div_iff₀ hp]
    simpa [mul_comm, div_eq_mul_inv] using (tanh_enclosure hx).1
  have hratio' : 1 / (1+3*x^2) ≤ Real.tanh x / x :=
    (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])).trans hratio
  have hh : 1 ≤ Real.tanh x / x * (1+3*x^2) := (div_le_iff₀ (by positivity)).1 hratio'
  simpa [whithamSymbol, hz] using Real.sqrt_le_sqrt hh

theorem gravity_gap (q : ℝ) : (1 / 10 : ℝ) ≤ |whithamSymbol 0 q - 11 / 10| := by
  have h := gravity_symbol_le q
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem capillary_gap (q : ℝ) : (1 / 5 : ℝ) ≤ |whithamSymbol 3 q - 4 / 5| := by
  have h := capillary_symbol_ge q
  rw [abs_of_nonneg (by linarith)]
  linarith

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
