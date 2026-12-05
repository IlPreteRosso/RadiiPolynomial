import RadiiPolynomial.Certification.FinitePolynomial.Validate
import RadiiPolynomial.Certification.FinitePolynomial.DyadicBox
import RadiiPolynomial.Certification.FinitePolynomial.Exact

/-! # One polynomial system with exact and interval right-hand sides

The equations are `x₀² + x₁² = b₀` and `x₀ x₁ = b₁`. The rational
centre is `(1, 2)` and validation uses the coordinate maximum norm with
radius `1/10`. The finite checks use kernel reduction.

* `all_exact_inputs` covers every real input in the supplied measurement box.
* `encodings_agree` identifies the selected roots for the original rational
  box and its outward eight-bit dyadic enclosure.
* `zero_bit_rejected` records failure of the same check at zero bits.
* `unrestricted_uniqueness_fails` exhibits two solutions outside the scope
  of the local uniqueness assertion.
* `singleton_agrees` and `singleton_agrees_eight_bit` connect the exact
  singleton check to both interval routes at `b = (5, 2)`.
* `complexRoot_solves` transports the equation to complex coordinates.
  `complexRoot_unique` uses the complex validation in its own closed ball.
-/

open RadiiPolynomial
open RadiiPolynomial.Certification.FinitePolynomial
open MvPolyBridge
open scoped Matrix

namespace RadiiPolynomial.Examples.CertificationRoutes.MeasuredPair

def equation : Fin 2 → CompPoly 2 :=
  ![.add (.mul (.X 0) (.X 0)) (.mul (.X 1) (.X 1)), .mul (.X 0) (.X 1)]

def measurements : Box 2 :=
  ![⟨999 / 200, 1001 / 200, by norm_num⟩, ⟨999 / 500, 1001 / 500, by norm_num⟩]

def validation : Validation 2 where
  toFiniteNewton := {
    center := ![1, 2]
    inverse := !![-1 / 6, 2 / 3; 1 / 3, -1 / 3] }
  radius := 1 / 10
  radius_pos := by norm_num

theorem defect_value : validation.Z equation = 1 / 5 := by decide +kernel

theorem unrounded_displacement : validation.Y equation measurements = 7 / 3000 := by
  decide +kernel

theorem eight_bit_displacement : validation.Y equation (measurements.roundOut 8) = 1 / 256 := by
  decide +kernel

theorem zero_bit_displacement : validation.Y equation (measurements.roundOut 0) = 5 / 6 := by
  decide +kernel

theorem eight_bit_endpoints :
    ((measurements.roundOut 8) 0).lo = 639 / 128 ∧
    ((measurements.roundOut 8) 0).hi = 641 / 128 ∧
    ((measurements.roundOut 8) 1).lo = 511 / 256 ∧
    ((measurements.roundOut 8) 1).hi = 513 / 256 := by decide +kernel

theorem zero_bit_endpoints :
    ((measurements.roundOut 0) 0).lo = 4 ∧
    ((measurements.roundOut 0) 0).hi = 6 ∧
    ((measurements.roundOut 0) 1).lo = 1 ∧
    ((measurements.roundOut 0) 1).hi = 3 := by decide +kernel

theorem unrounded_check : validation.Checks equation measurements := by decide +kernel

theorem eight_bit_check : validation.Checks equation (measurements.roundOut 8) := by decide +kernel

theorem zero_bit_rejected : ¬ validation.Checks equation (measurements.roundOut 0) := by
  decide +kernel

def Solves (b x : Fin 2 → ℝ) : Prop :=
  x 0 ^ 2 + x 1 ^ 2 = b 0 ∧ x 0 * x 1 = b 1

theorem equation_iff (b x : Fin 2 → ℝ) :
    (∀ i, (equation i).evalBanach x = b i) ↔ Solves b x := by
  rw [Fin.forall_fin_two]
  simp [equation, CompPoly.evalBanach, Solves, pow_two]

theorem contains_iff (b : Fin 2 → ℝ) :
    measurements.Contains b ↔
      (999 / 200 : ℝ) ≤ b 0 ∧ b 0 ≤ 1001 / 200 ∧
      (999 / 500 : ℝ) ≤ b 1 ∧ b 1 ≤ 1001 / 500 := by
  simp only [Box.Contains, Fin.forall_fin_two, LeanCert.Core.IntervalRat.mem_def]
  norm_num [measurements, and_assoc]

theorem open_region_iff (x : Fin 2 → ℝ) :
    x ∈ Metric.ball validation.centerR (validation.radius : ℝ) ↔
      |x 0 - 1| < 1 / 10 ∧ |x 1 - 2| < 1 / 10 := by
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num [validation]), Fin.forall_fin_two]
  norm_num [Validation.centerR, validation, Real.dist_eq]

theorem closed_region_iff (x : Fin 2 → ℝ) :
    x ∈ Metric.closedBall validation.centerR (validation.radius : ℝ) ↔
      |x 0 - 1| ≤ 1 / 10 ∧ |x 1 - 2| ≤ 1 / 10 := by
  rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num [validation]), Fin.forall_fin_two]
  norm_num [Validation.centerR, validation, Real.dist_eq]

def Certified (b x : Fin 2 → ℝ) : Prop :=
  (|x 0 - 1| < 1 / 10 ∧ |x 1 - 2| < 1 / 10) ∧
  Solves b x ∧
  ∀ y : Fin 2 → ℝ, (|y 0 - 1| ≤ 1 / 10 ∧ |y 1 - 2| ≤ 1 / 10) → Solves b y → y = x

theorem certify {box : Box 2} (hc : validation.Checks equation box)
    {b : Fin 2 → ℝ} (hb : box.Contains b) : ∃ x, Certified b x := by
  obtain ⟨x, hx, hroot, hunique⟩ := validation.exists_solution equation hc hb
  exact ⟨x, (open_region_iff x).mp hx, (equation_iff b x).mp hroot,
    fun y hy h => hunique y ((closed_region_iff y).mpr hy) ((equation_iff b y).mpr h)⟩

noncomputable def certifiedRoot {box : Box 2} (hc : validation.Checks equation box)
    {b : Fin 2 → ℝ} (hb : box.Contains b) : Fin 2 → ℝ :=
  (certify hc hb).choose

theorem certifiedRoot_spec {box : Box 2} (hc : validation.Checks equation box)
    {b : Fin 2 → ℝ} (hb : box.Contains b) : Certified b (certifiedRoot hc hb) :=
  (certify hc hb).choose_spec

theorem all_exact_inputs (b : Fin 2 → ℝ)
    (h : (999 / 200 : ℝ) ≤ b 0 ∧ b 0 ≤ 1001 / 200 ∧
      (999 / 500 : ℝ) ≤ b 1 ∧ b 1 ≤ 1001 / 500) :
    ∃ x, Certified b x :=
  certify unrounded_check ((contains_iff b).mpr h)

theorem eight_bit_original_inputs {b : Fin 2 → ℝ} (hb : measurements.Contains b) :
    Certified b (certifiedRoot eight_bit_check (hb.roundOut 8)) :=
  certifiedRoot_spec eight_bit_check (hb.roundOut 8)

theorem encodings_agree {b : Fin 2 → ℝ} (hb : measurements.Contains b) :
    certifiedRoot unrounded_check hb = certifiedRoot eight_bit_check (hb.roundOut 8) := by
  obtain ⟨hopen, hroot, _⟩ := certifiedRoot_spec unrounded_check hb
  exact (eight_bit_original_inputs hb).2.2 _ ⟨hopen.1.le, hopen.2.le⟩ hroot

theorem unrestricted_uniqueness_fails :
    ∃ b : Fin 2 → ℝ, measurements.Contains b ∧
      ∃ x y : Fin 2 → ℝ, Solves b x ∧ Solves b y ∧ x ≠ y := by
  refine ⟨![5, 2], (contains_iff _).mpr ?_, ![1, 2], ![2, 1], ?_, ?_, ?_⟩
  · norm_num
  · norm_num [Solves]
  · norm_num [Solves]
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num at h0

/-- The central rational measurement, viewed as a singleton right-hand side. -/
def singletonRhs : Fin 2 → ℚ := ![5, 2]

/-- Rational data shared by the singleton real and complex checks. -/
theorem singleton_accepted :
    (validation.toFiniteNewton.forRhs equation singletonRhs validation.radius).Accepts := by
  decide +kernel

theorem singleton_mem : measurements.Contains (fun i => CompPoly.ratMap ℝ (singletonRhs i)) := by
  apply (contains_iff _).mpr
  norm_num [CompPoly.ratMap_apply, singletonRhs]

/-- The exact system is certified using the original centre, return matrix and radius. -/
theorem singleton_real :
    ∃! x ∈ Metric.closedBall (fun i => CompPoly.ratMap ℝ (validation.center i)) (validation.radius : ℝ),
      CompPoly.SystemSolves equation (fun i => CompPoly.ratMap ℝ (singletonRhs i)) x :=
  validation.toFiniteNewton.existsUnique_rhs ℝ equation singletonRhs validation.radius
    singleton_accepted

/-- Choose the solution supplied by the exact singleton check. -/
noncomputable def singletonRoot : Fin 2 → ℝ := singleton_real.exists.choose

theorem singletonRoot_spec :
    singletonRoot ∈ Metric.closedBall (fun i => CompPoly.ratMap ℝ (validation.center i))
      (validation.radius : ℝ) ∧
    CompPoly.SystemSolves equation (fun i => CompPoly.ratMap ℝ (singletonRhs i)) singletonRoot :=
  singleton_real.exists.choose_spec

/-- Both numerical descriptions certify the same local real solution at the singleton input. -/
theorem singleton_agrees :
    singletonRoot = certifiedRoot unrounded_check singleton_mem := by
  obtain ⟨hopen, hroot, _⟩ := certifiedRoot_spec unrounded_check singleton_mem
  have hregion : certifiedRoot unrounded_check singleton_mem ∈
      Metric.closedBall validation.centerR (validation.radius : ℝ) :=
    (closed_region_iff _).mpr ⟨hopen.1.le, hopen.2.le⟩
  exact singleton_real.unique singletonRoot_spec
    ⟨hregion, (equation_iff _ _).mpr hroot⟩

/-- The same local real solution is selected by the eight-bit validation. -/
theorem singleton_agrees_eight_bit :
    singletonRoot = certifiedRoot eight_bit_check (singleton_mem.roundOut 8) :=
  singleton_agrees.trans (encodings_agree singleton_mem)

/-- Embed the exact real solution in the complex coordinate algebra. -/
noncomputable def complexRoot : Fin 2 → ℂ := fun i => algebraMap ℝ ℂ (singletonRoot i)

theorem complexRoot_solves :
    CompPoly.SystemSolves equation (fun i => CompPoly.ratMap ℂ (singletonRhs i)) complexRoot :=
  singletonRoot_spec.2.map (Algebra.ofId ℝ ℂ)

/-- The coordinate embedding preserves membership in this particular validation ball. -/
theorem complexRoot_mem :
    complexRoot ∈ Metric.closedBall (fun i => CompPoly.ratMap ℂ (validation.center i))
      (validation.radius : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (validation.radius : ℝ) := by norm_num [validation]
  rw [Metric.mem_closedBall, dist_pi_le_iff hnonneg] at ⊢
  have h := singletonRoot_spec.1
  rw [Metric.mem_closedBall, dist_pi_le_iff hnonneg] at h
  intro i
  change dist (Complex.ofReal (singletonRoot i)) (Complex.ofReal (validation.center i : ℝ)) ≤
    (validation.radius : ℝ)
  rw [Complex.isometry_ofReal.dist_eq]
  exact h i

/-- Complex uniqueness uses the exact Newton validation in the complex maximum-norm ball. -/
theorem complexRoot_unique (z : Fin 2 → ℂ)
    (hz : z ∈ Metric.closedBall (fun i => CompPoly.ratMap ℂ (validation.center i))
      (validation.radius : ℝ))
    (hzero : CompPoly.SystemSolves equation (fun i => CompPoly.ratMap ℂ (singletonRhs i)) z) :
    z = complexRoot :=
  (validation.toFiniteNewton.existsUnique_rhs ℂ equation singletonRhs validation.radius
    singleton_accepted).unique ⟨hz, hzero⟩ ⟨complexRoot_mem, complexRoot_solves⟩

end RadiiPolynomial.Examples.CertificationRoutes.MeasuredPair
