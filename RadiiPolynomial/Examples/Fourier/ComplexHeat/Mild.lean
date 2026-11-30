import RadiiPolynomial.Examples.Fourier.ComplexHeat.Certificate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.MetricSpace.Contracting

/-!
The local fixed-point argument uses a strongly continuous contractive family acting on
a Banach state space. The time interval is normalized to [0, 1]. The step length is
included in the bound for the quadratic term.
-/

noncomputable section

open Set MeasureTheory Metric
open scoped unitInterval

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

section Volterra

variable {E 𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Segment (E : Type*) [TopologicalSpace E] := C(I, E)

def segmentExtend (u : Segment E) (t : ℝ) : E :=
  u (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_segmentExtend (u : Segment E) : Continuous (segmentExtend u) :=
  u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_segmentExtend_le (u : Segment E) (t : ℝ) : ‖segmentExtend u t‖ ≤ ‖u‖ :=
  u.norm_coe_le_norm _

/-- A Volterra integral with a strongly continuous operator family. -/
def volterraMap (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2)) (u : Segment E) : Segment E :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (segmentExtend u s), by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
      continuous_subtype_val
    exact hS.comp ((continuous_subtype_val.comp continuous_fst |>.sub continuous_snd).prodMk
      ((continuous_segmentExtend u).comp continuous_snd))⟩

omit [CompleteSpace E] in
theorem norm_volterraMap_le (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2))
    (hcontract : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1) (u : Segment E) : ‖volterraMap S hS u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  change ‖∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (segmentExtend u s)‖ ≤ ‖u‖
  have ht := t.property
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖)
    (f := fun s : ℝ => S ((t : ℝ) - s) (segmentExtend u s)) (a := 0) (b := (t : ℝ))
    (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      calc
        _ ≤ ‖S ((t : ℝ) - s)‖ * ‖segmentExtend u s‖ := (S _).le_opNorm _
        _ ≤ 1 * ‖u‖ := mul_le_mul (hcontract _ (sub_nonneg.2 hs.2))
          (norm_segmentExtend_le u s) (norm_nonneg _) zero_le_one
        _ = ‖u‖ := one_mul _)
  rw [sub_zero, abs_of_nonneg ht.1] at he
  exact he.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 (norm_nonneg u))

omit [CompleteSpace E] in
theorem volterraMap_sub (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2)) (u v : Segment E) :
    volterraMap S hS (u - v) = volterraMap S hS u - volterraMap S hS v := by
  apply ContinuousMap.ext
  intro t
  have hc (w : Segment E) : Continuous (fun s : ℝ => S ((t : ℝ) - s) (segmentExtend w s)) :=
    hS.comp ((continuous_const.sub continuous_id).prodMk (continuous_segmentExtend w))
  change ∫ s in 0..(t : ℝ), S ((t : ℝ) - s) (segmentExtend u s - segmentExtend v s) = _
  simp_rw [map_sub]
  exact intervalIntegral.integral_sub ((hc u).intervalIntegrable _ _)
    ((hc v).intervalIntegrable _ _)

end Volterra

section Quadratic

variable {E 𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Pointwise quadratic map associated with a bounded bilinear map. -/
def quadraticPath (B : E →L[𝕜] E →L[𝕜] E) (u : Segment E) : Segment E :=
  ⟨fun t => B (u t) (u t), (B.continuous.comp u.continuous).clm_apply u.continuous⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem norm_quadraticPath_sub_le (B : E →L[𝕜] E →L[𝕜] E)
    {κ : ℝ} (hκ : ∀ x y, ‖B x y‖ ≤ κ * ‖x‖ * ‖y‖) (hκ0 : 0 ≤ κ) (u v : Segment E) :
    ‖quadraticPath B u - quadraticPath B v‖ ≤ κ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖B (u t) (u t) - B (v t) (v t)‖ ≤ _
  have he : B (u t) (u t) - B (v t) (v t) =
      B (u t - v t) (u t) + B (v t) (u t - v t) := by
    rw [map_sub, sub_apply, map_sub]
    abel
  rw [he]
  have huv : ‖u t - v t‖ ≤ ‖u - v‖ := (u - v).norm_coe_le_norm t
  calc
    _ ≤ ‖B (u t - v t) (u t)‖ + ‖B (v t) (u t - v t)‖ := norm_add_le _ _
    _ ≤ κ * ‖u - v‖ * ‖u‖ + κ * ‖v‖ * ‖u - v‖ := by
      apply add_le_add
      · refine (hκ _ _).trans ?_
        gcongr
        exact u.norm_coe_le_norm t
      · refine (hκ _ _).trans ?_
        gcongr
        exact v.norm_coe_le_norm t
    _ = _ := by ring

/-- Mild step with prescribed initial state and a normalized quadratic term. -/
def mildMap (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2))
    (B : E →L[𝕜] E →L[𝕜] E) (a : E) (u : Segment E) : Segment E :=
  (⟨fun t => S (t : ℝ) a, hS.comp (continuous_subtype_val.prodMk continuous_const)⟩ : Segment E) +
    volterraMap S hS (quadraticPath B u)

omit [CompleteSpace E] in
theorem mildMap_at_start (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2))
    (B : E →L[𝕜] E →L[𝕜] E) (a : E) (u : Segment E) :
    mildMap S hS B a u 0 = S 0 a := by
  change S 0 a + (∫ s in (0 : ℝ)..0, S (0 - s) (segmentExtend (quadraticPath B u) s)) = _
  simp

omit [CompleteSpace E] in
theorem norm_mildMap_sub_le (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2))
    (hcontract : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
    (B : E →L[𝕜] E →L[𝕜] E) (a : E)
    {κ : ℝ} (hκ : ∀ x y, ‖B x y‖ ≤ κ * ‖x‖ * ‖y‖) (hκ0 : 0 ≤ κ)
    (u v : Segment E) :
    ‖mildMap S hS B a u - mildMap S hS B a v‖ ≤
      κ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have h :
      mildMap S hS B a u - mildMap S hS B a v =
        volterraMap S hS (quadraticPath B u - quadraticPath B v) := by
    rw [volterraMap_sub]
    unfold mildMap
    abel
  rw [h]
  exact (norm_volterraMap_le S hS hcontract _).trans (norm_quadraticPath_sub_le B hκ hκ0 u v)

/-- A validated residual bound about a specified path produces an actual mild solution in
the closed trajectory ball. The initial state can already be enclosed by a previous step. -/
theorem exists_mildStep
    (S : ℝ → E →L[𝕜] E)
    (hS : Continuous (fun z : ℝ × E => S z.1 z.2))
    (hcontract : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1) (hs0 : S 0 = ContinuousLinearMap.id 𝕜 E)
    (B : E →L[𝕜] E →L[𝕜] E) (a : E) (p : Segment E)
    {κ P δ r : ℝ} (hκ : ∀ x y, ‖B x y‖ ≤ κ * ‖x‖ * ‖y‖) (hκ0 : 0 ≤ κ)
    (hP : ‖p‖ ≤ P) (hδ : ‖mildMap S hS B a p - p‖ ≤ δ)
    (hr : 0 ≤ r) (hself : δ + κ * (2 * P + r) * r ≤ r)
    (hcon : κ * (2 * (P + r)) < 1) :
    ∃ u : Segment E, ‖u - p‖ ≤ r ∧ mildMap S hS B a u = u ∧ u 0 = a := by
  let T := mildMap S hS B a
  let Q := closedBall p r
  have hQ : ∀ u ∈ Q, ‖u‖ ≤ P + r := by
    intro u hu
    have hn : ‖u - p‖ ≤ r := by simpa [Q, mem_closedBall, dist_eq_norm] using hu
    calc
      ‖u‖ = ‖u - p + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ P + r := by linarith
  have hmaps : MapsTo T Q Q := by
    intro u hu
    have hnorm : ‖u - p‖ ≤ r := by simpa [Q, dist_eq_norm] using hu
    have hP0 := (norm_nonneg _).trans hP
    have hdiff := norm_mildMap_sub_le S hS hcontract B a hκ hκ0 u p
    change dist (T u) p ≤ r
    rw [dist_eq_norm]
    calc
      _ = ‖T u - T p + (T p - p)‖ := by congr 1; abel
      _ ≤ ‖T u - T p‖ + ‖T p - p‖ := norm_add_le _ _
      _ ≤ κ * (2 * P + r) * r + δ := by
        apply add_le_add _ hδ
        refine hdiff.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hQ u hu]) hκ0)
          hnorm (norm_nonneg _) (by positivity)
      _ ≤ r := by linarith
  have hLip : ∀ u ∈ Q, ∀ v ∈ Q, dist (T u) (T v) ≤
      (κ * (2 * (P + r))) * dist u v := by
    intro u hu v hv
    simp only [dist_eq_norm]
    refine (norm_mildMap_sub_le S hS hcontract B a hκ hκ0 u v).trans ?_
    gcongr
    linarith [hQ u hu, hQ v hv]
  have hcontracting :
      ContractingWith (Real.toNNReal (κ * (2 * (P + r)))) (hmaps.restrict T Q Q) :=
    ⟨Real.toNNReal_lt_one.mpr hcon, LipschitzWith.of_dist_le' fun x y => hLip x x.2 y y.2⟩
  obtain ⟨u, hu, hfix, _⟩ := hcontracting.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨u, by simpa [Q, dist_eq_norm] using hu, hfix.eq, ?_⟩
  rw [← hfix.eq]
  simp [T, mildMap_at_start, hs0]

end Quadratic

end RadiiPolynomial.Examples.Fourier.ComplexHeat
