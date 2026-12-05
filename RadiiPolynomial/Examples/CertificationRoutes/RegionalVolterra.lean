import RadiiPolynomial.Core.FixedPoint
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A reciprocal Volterra equation on [0, 1]

An invariant set defined by `0 ≤ u ≤ 1/2` supplies existence. The larger
comparison region `u > −1/2` supplies uniqueness by the same pairwise
bound `4/9`. `not_complete_U` checks that this comparison region is
incomplete. The proof uses analytic estimates on the continuous-function
space.

`exists_physical` gives a single state satisfying the integral equation
and the IVP `u' = 1 / (2 + u)`, `u(0) = 0`. Trajectories are continuous
on the closed interval and the differential equation holds in its
interior.
-/

noncomputable section
open Set MeasureTheory

namespace RadiiPolynomial.Examples.CertificationRoutes.RegionalVolterra

abbrev Time := Icc (0 : ℝ) 1
abbrev State := C(Time, ℝ)

/-- An extension used to integrate over real intervals and take interior derivatives. -/
def extend (u : State) (t : ℝ) : ℝ :=
  u (projIcc 0 1 zero_le_one t)

@[simp] theorem extend_at (u : State) (t : Time) : extend u t = u t := by
  rw [extend, projIcc_of_mem zero_le_one t.property]

theorem continuous_extend (u : State) : Continuous (extend u) :=
  u.continuous.comp continuous_projIcc

def S : Set State := {u | ∀ t : Time, 0 ≤ u t ∧ u t ≤ 1 / 2}
def U : Set State := {u | ∀ t : Time, -(1 / 2 : ℝ) < u t}

theorem subset_U : S ⊆ U := by
  intro u hu t
  linarith [(hu t).1]

theorem zero_mem_S : (0 : State) ∈ S := by
  intro t
  change (0 : ℝ) ≤ 0 ∧ 0 ≤ 1 / 2
  norm_num

theorem strict_regions : S ⊂ U := by
  apply ssubset_iff_subset_ne.mpr
  refine ⟨subset_U, ?_⟩
  let u : State := ContinuousMap.const Time (-(1 / 4 : ℝ))
  have hu : u ∈ U := by
    intro t
    change -(1 / 2 : ℝ) < -(1 / 4 : ℝ)
    norm_num
  intro h
  rw [← h] at hu
  have hb := (hu ⟨0, left_mem_Icc.mpr zero_le_one⟩).1
  change (0 : ℝ) ≤ -(1 / 4 : ℝ) at hb
  norm_num at hb

theorem closed_S : IsClosed S := by
  have h : S = ⋂ t : Time, (fun u : State => u t) ⁻¹' Icc (0 : ℝ) (1 / 2) := by
    ext u
    simp [S]
  rw [h]
  exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)

/-- The comparison set itself cannot be used as the complete existence region. -/
theorem not_complete_U : ¬ IsComplete U := by
  intro h
  let constants : ℝ → State := ContinuousMap.const Time
  have hcont : Continuous constants := by
    apply (show LipschitzWith 1 constants from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le dist_nonneg).2 fun _ => le_rfl
  have hpre : constants ⁻¹' U = Ioi (-(1 / 2 : ℝ)) := by
    ext x
    change (∀ t : Time, -(1 / 2 : ℝ) < x) ↔ -(1 / 2 : ℝ) < x
    exact ⟨fun hx => hx ⟨0, left_mem_Icc.mpr zero_le_one⟩, fun hx _ => hx⟩
  have hc := h.isClosed.preimage hcont
  rw [hpre] at hc
  have hb : -(1 / 2 : ℝ) ∈ closure (Ioi (-(1 / 2 : ℝ))) := by
    rw [closure_Ioi (-(1 / 2 : ℝ))]
    exact self_mem_Ici
  rw [hc.closure_eq] at hb
  exact (lt_irrefl (-(1 / 2 : ℝ))) (mem_Ioi.mp hb)

def rhs (u : State) (t : ℝ) : ℝ := 1 / (2 + extend u t)

theorem continuous_rhs {u : State} (hu : u ∈ U) : Continuous (rhs u) := by
  unfold rhs
  refine continuous_const.div (continuous_const.add (continuous_extend u)) fun t => ?_
  have ht := hu (projIcc 0 1 zero_le_one t)
  change (2 : ℝ) + u (projIcc 0 1 zero_le_one t) ≠ 0
  linarith

def primitive (u : State) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, rhs u s

theorem hasDerivAt_primitive {u : State} (hu : u ∈ U) (t : ℝ) :
    HasDerivAt (primitive u) (rhs u t) t :=
  ((continuous_rhs hu).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The step equals the Volterra solution operator on U and equals zero outside U. -/
def step (u : State) : State := by
  classical
  have continuousPrimitive (hu : u ∈ U) : Continuous (primitive u) :=
    (show Differentiable ℝ (primitive u) from
      fun t => (hasDerivAt_primitive hu t).differentiableAt).continuous
  exact if hu : u ∈ U then
    ⟨fun t => primitive u t, (continuousPrimitive hu).comp continuous_subtype_val⟩
  else 0

theorem step_apply {u : State} (hu : u ∈ U) (t : Time) :
    step u t = primitive u t := by
  classical
  simp [step, hu]

theorem step_outside {u : State} (hu : u ∉ U) : step u = 0 := by
  classical
  simp [step, hu]

theorem mapsTo_step : MapsTo step S S := by
  intro u hu t
  have hcont := continuous_rhs (subset_U hu)
  have hbounds (x : ℝ) : 0 ≤ rhs u x ∧ rhs u x ≤ 1 / 2 := by
    have hx : 0 ≤ extend u x := (hu (projIcc 0 1 zero_le_one x)).1
    have hp : 0 < 2 + extend u x := by linarith
    refine ⟨one_div_nonneg.mpr hp.le, (div_le_iff₀ hp).2 ?_⟩
    linarith
  rw [step_apply (subset_U hu)]
  refine ⟨intervalIntegral.integral_nonneg_of_forall t.property.1 (fun x => (hbounds x).1), ?_⟩
  have hle := intervalIntegral.integral_mono (μ := volume) t.property.1
    (hcont.intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t) (fun x => (hbounds x).2)
  refine hle.trans ?_
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  linarith [t.property.2]

theorem reciprocal_bound {x y : ℝ} (hx : -(1 / 2 : ℝ) < x) (hy : -(1 / 2 : ℝ) < y) :
    ‖1 / (2 + x) - 1 / (2 + y)‖ ≤ (4 / 9 : ℝ) * ‖x - y‖ := by
  have hx' : 0 < 2 + x := by linarith
  have hy' : 0 < 2 + y := by linarith
  have hprod : (9 / 4 : ℝ) ≤ (2 + x) * (2 + y) := by
    have h := mul_le_mul (show (3 / 2 : ℝ) ≤ 2 + x by linarith)
      (show (3 / 2 : ℝ) ≤ 2 + y by linarith) (by norm_num) hx'.le
    convert h using 1
    norm_num
  have hdiff : 1 / (2 + x) - 1 / (2 + y) = (y - x) / ((2 + x) * (2 + y)) := by
    field_simp [hx'.ne', hy'.ne']
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hx' hy'), abs_sub_comm y x]
  apply (div_le_iff₀ (mul_pos hx' hy')).2
  calc
    |x - y| = (4 / 9 * |x - y|) * (9 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

theorem step_dist {u v : State} (hu : u ∈ U) (hv : v ∈ U) :
    dist (step u) (step v) ≤ (4 / 9 : ℝ) * dist u v := by
  have hnonneg : 0 ≤ (4 / 9 : ℝ) * dist u v := by positivity
  apply (ContinuousMap.dist_le hnonneg).2
  intro t
  rw [step_apply hu, step_apply hv, dist_eq_norm]
  unfold primitive
  rw [← intervalIntegral.integral_sub ((continuous_rhs hu).intervalIntegrable 0 t)
    ((continuous_rhs hv).intervalIntegrable 0 t)]
  calc
    _ ≤ ((4 / 9 : ℝ) * dist u v) * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      let a := projIcc 0 1 zero_le_one x
      calc
        ‖rhs u x - rhs v x‖ ≤ (4 / 9 : ℝ) * ‖u a - v a‖ :=
          reciprocal_bound (hu a) (hv a)
        _ ≤ (4 / 9 : ℝ) * dist u v :=
          mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact
            ContinuousMap.dist_apply_le_dist a) (by norm_num)
    _ ≤ _ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right hnonneg t.property.2

def IntegralEquation (u : State) : Prop := ∀ t : Time, u t = primitive u t

theorem integral_iff_fixed {u : State} (hu : u ∈ U) : IntegralEquation u ↔ step u = u := by
  constructor
  · intro h
    ext t
    exact (step_apply hu t).trans (h t).symm
  · intro h t
    exact (congrArg (fun v : State => v t) h).symm.trans (step_apply hu t)

theorem exists_integral :
    ∃ u ∈ S, IntegralEquation u ∧ ∀ v ∈ U, IntegralEquation v → v = u :=
  RadiiPolynomial.exists_solution_of_mapsTo subset_U closed_S.isComplete ⟨0, zero_mem_S⟩
    mapsTo_step (fun _ hu _ hv => step_dist hu hv) (by norm_num)
    (fun _ hu => (integral_iff_fixed (subset_U hu)).mpr)
    (fun _ hv => (integral_iff_fixed hv).mp)

/-- The state is continuous on the closed interval. Its derivative is requested only in the
    interior, where the extension agrees locally with the state. -/
def IVP (u : State) : Prop :=
  extend u 0 = 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend u) (rhs u t) t

theorem integral_iff_ivp {u : State} (hu : u ∈ U) : IntegralEquation u ↔ IVP u := by
  constructor
  · intro h
    have heq : EqOn (extend u) (primitive u) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact (extend_at u ⟨t, ht⟩).trans (h ⟨t, ht⟩)
    refine ⟨?_, fun t ht => ?_⟩
    · simpa [primitive] using heq (left_mem_Icc.mpr zero_le_one)
    · apply (hasDerivAt_primitive hu t).congr_of_eventuallyEq
      exact Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx =>
        heq (Ioo_subset_Icc_self hx)
  · rintro ⟨hzero, hderiv⟩ t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      (continuous_extend u).continuousOn
      (fun x hx => hderiv x ⟨hx.1, hx.2.trans_le t.property.2⟩)
      ((continuous_rhs hu).intervalIntegrable 0 t)
    simpa only [primitive, hzero, sub_zero, extend_at] using h.symm

/-- The same continuous state solves both equations and is unique on the closed interval
    among trajectories in U satisfying either equation. -/
theorem exists_integral_and_ivp :
    ∃ u ∈ S, IntegralEquation u ∧ IVP u ∧
      (∀ v ∈ U, IntegralEquation v → v = u) ∧
      (∀ v ∈ U, IVP v → v = u) := by
  obtain ⟨u, hu, heq, huniq⟩ := exists_integral
  exact ⟨u, hu, heq, (integral_iff_ivp (subset_U hu)).mp heq, huniq,
    fun v hv hp => huniq v hv ((integral_iff_ivp hv).mpr hp)⟩

/-- Restrict an arbitrary real trajectory to the physical interval before using uniqueness. -/
theorem eqOn_of_real_ivp {u : State}
    (hu : ∀ w ∈ U, IVP w → w = u) (v : ℝ → ℝ) (hcont : ContinuousOn v (Icc 0 1))
    (hU : ∀ t ∈ Icc 0 1, -(1 / 2 : ℝ) < v t) (h₀ : v 0 = 0)
    (hderiv : ∀ t ∈ Ioo 0 1, HasDerivAt v (1 / (2 + v t)) t) :
    EqOn v (extend u) (Icc 0 1) := by
  let w : State := ⟨fun t => v t, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hw : w ∈ U := fun t => hU t t.property
  have heq : EqOn (extend w) v (Icc 0 1) :=
    fun t ht => extend_at w ⟨t, ht⟩
  have hIVP : IVP w := by
    refine ⟨(heq (left_mem_Icc.mpr zero_le_one)).trans h₀, fun t ht => ?_⟩
    rw [rhs, heq (Ioo_subset_Icc_self ht)]
    exact (hderiv t ht).congr_of_eventuallyEq <|
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx => heq (Ioo_subset_Icc_self hx)
  rw [← hu w hw hIVP]
  exact heq.symm

/-- Physical uniqueness for trajectories continuous on the closed interval, with the
    ordinary differential equation on its interior. -/
theorem exists_physical :
    ∃ u ∈ S, IntegralEquation u ∧ IVP u ∧
      (∀ w ∈ U, IntegralEquation w → w = u) ∧
      ∀ (v : ℝ → ℝ), ContinuousOn v (Icc 0 1) →
        (∀ t ∈ Icc 0 1, -(1 / 2 : ℝ) < v t) → v 0 = 0 →
        (∀ t ∈ Ioo 0 1, HasDerivAt v (1 / (2 + v t)) t) → EqOn v (extend u) (Icc 0 1) := by
  obtain ⟨u, hu, heq, hp, hir, hivp⟩ := exists_integral_and_ivp
  exact ⟨u, hu, heq, hp, hir, eqOn_of_real_ivp hivp⟩

/-- The reciprocal can expand even where both denominators are positive. -/
theorem reciprocal_expands :
    ‖1 / (2 + (-(3 / 2 : ℝ))) - 1 / (2 + (-1 : ℝ))‖ >
      ‖-(3 / 2 : ℝ) - (-1 : ℝ)‖ := by
  norm_num [Real.norm_eq_abs, abs_of_neg]

/-- Setting the step to zero outside U gives no global strict contraction. -/
theorem not_global_contraction :
    ¬ ∃ q : ℝ, q < 1 ∧ ∀ u v : State, dist (step u) (step v) ≤ q * dist u v := by
  rintro ⟨q, hq, hLip⟩
  let v : State := ContinuousMap.const Time (-(1 / 2 : ℝ))
  let t : Time := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hv : v ∉ U := fun h => (lt_irrefl _) (h t)
  have hz : step (0 : State) t = 1 / 2 := by
    rw [step_apply (subset_U zero_mem_S)]
    change (∫ s in (0 : ℝ)..1, (1 / (2 + 0) : ℝ)) = 1 / 2
    norm_num [intervalIntegral.integral_const, smul_eq_mul]
  have hout : (1 / 2 : ℝ) ≤ dist (step 0) (step v) := by
    have hd := ContinuousMap.dist_apply_le_dist (f := step 0) (g := step v) t
    rw [hz, step_outside hv] at hd
    rw [step_outside hv]
    simpa [Real.dist_eq, abs_of_nonneg] using hd
  have hin : dist (0 : State) v ≤ 1 / 2 :=
    (ContinuousMap.dist_le (by norm_num)).2 fun a => by
      change dist (0 : ℝ) (-(1 / 2 : ℝ)) ≤ 1 / 2
      norm_num [Real.dist_eq, abs_of_nonneg]
  have hin_pos : 0 < dist (0 : State) v := by
    have hd := ContinuousMap.dist_apply_le_dist (f := 0) (g := v) t
    change dist (0 : ℝ) (-(1 / 2 : ℝ)) ≤ _ at hd
    exact lt_of_lt_of_le (by norm_num [Real.dist_eq]) hd
  have hlt := mul_lt_mul_of_pos_right hq hin_pos
  rw [one_mul] at hlt
  exact (not_lt_of_ge (hout.trans (hLip 0 v))) (hlt.trans_le hin)

end RadiiPolynomial.Examples.CertificationRoutes.RegionalVolterra
