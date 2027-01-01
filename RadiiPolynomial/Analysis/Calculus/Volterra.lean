import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness by the Volterra difference equation

Only the difference of two paths is integrated. A bound on the propagator and
a pointwise bound on the forcing difference give a scalar Grönwall inequality
for the accumulated distance. For quadratic forcing the latter bound follows
from continuity of the two paths on a compact interval and bilinearity.
-/

open Set MeasureTheory

namespace RadiiPolynomial

variable {E 𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E]

/-- If the continuous difference `u - v` on `[0,T]` equals the integral of
`S (t - s) (w s)` from zero to each `t`, then the paths agree on that interval
provided `‖S r‖ ≤ M` and `‖w s‖ ≤ K * ‖u s - v s‖` there. No smallness of `M * K` is needed. -/
theorem eqOn_of_volterra_sub {T : ℝ} (S : ℝ → E →L[𝕜] E)
    {M : ℝ} (hS : ∀ r ∈ Icc 0 T, ‖S r‖ ≤ M)
    {u v : ℝ → E} (hc : ContinuousOn (u - v) (Icc 0 T)) (w : ℝ → E)
    {K : ℝ} (hw : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ K * ‖u s - v s‖)
    (he : ∀ t ∈ Icc 0 T, u t - v t = ∫ s in (0 : ℝ)..t, S (t - s) (w s)) :
    EqOn u v (Icc 0 T) := by
  let d := fun s : ℝ => ‖u s - v s‖
  let F := fun t : ℝ => ∫ s in (0 : ℝ)..t, d s
  let L := |M| * |K|
  have hd : ContinuousOn d (Icc 0 T) := hc.norm
  have sub (t : ℝ) (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ Icc 0 T :=
    uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt F (d t) (Icc 0 T) t := by
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hd.mono (sub t ht)).intervalIntegrable
      (hd.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hd t ht)
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) : d t ≤ L * F t := by
    unfold d F
    rw [he t ht, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (.of_forall ?_) (continuousOn_const.mul (hd.mono (sub t ht))).intervalIntegrable
    intro s hs
    have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
    have hst : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    calc
      _ ≤ ‖S (t - s)‖ * ‖w s‖ := (S _).le_opNorm _
      _ ≤ |M| * (|K| * d s) :=
        mul_le_mul ((hS _ hts).trans (le_abs_self _))
          ((hw s hst).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
          (norm_nonneg _) (abs_nonneg _)
      _ = L * d s := (mul_assoc _ _ _).symm
  have hz : ∀ t ∈ Icc 0 T, F t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := L) (f' := d)
      (fun t ht => (hf t ht).continuousWithinAt)
      (fun t ht => HasDerivWithinAt.mono_of_mem_nhdsWithin
        (hf t (Ico_subset_Icc_self ht))
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)))
      (by simp [F]) ?_
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d t from norm_nonneg _)]
    exact (bound t ⟨ht.1, ht.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by unfold L; positivity))
  intro t ht
  have hb := bound t ht
  rw [hz t ht, mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

/-- Two continuous paths on `[0,T]` agree there if their difference is the integral
of the propagated difference `B (u s) (u s) - B (v s) (v s)` from zero to each `t`.
Uniform boundedness of `S` and bounded bilinearity of `B` suffice. Compactness gives
the path bounds in the forcing estimate. -/
theorem eqOn_of_quadratic_volterra_sub {T : ℝ} (S : ℝ → E →L[𝕜] E)
    {M : ℝ} (hS : ∀ r ∈ Icc 0 T, ‖S r‖ ≤ M) (B : E →L[𝕜] E →L[𝕜] E)
    {u v : ℝ → E} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, u t - v t =
      ∫ s in (0 : ℝ)..t, S (t - s) (B (u s) (u s) - B (v s) (v s))) :
    EqOn u v (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hu.norm.add hv.norm)
  refine eqOn_of_volterra_sub S hS (u := u) (v := v) (hu.sub hv)
    (fun s => B (u s) (u s) - B (v s) (v s))
    (K := ‖B‖ * C) ?_ he
  intro s hs
  let x := u s
  let y := v s
  have hxy : ‖x‖ + ‖y‖ ≤ C := (Real.le_norm_self _).trans (hC s hs)
  have e : B x x - B y y = B (x - y) x + B y (x - y) := by
    rw [map_sub, sub_apply, map_sub]
    abel
  change ‖B x x - B y y‖ ≤ ‖B‖ * C * ‖x - y‖
  rw [e]
  calc
    _ ≤ ‖B (x - y) x‖ + ‖B y (x - y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖x - y‖ * ‖x‖ + ‖B‖ * ‖y‖ * ‖x - y‖ :=
      add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
      (norm_nonneg _)

end RadiiPolynomial
