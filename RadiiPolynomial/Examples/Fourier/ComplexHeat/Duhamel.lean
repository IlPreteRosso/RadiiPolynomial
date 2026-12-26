import RadiiPolynomial.Examples.Fourier.ComplexHeat.FourierMild
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-!
The variation-of-constants formula is checked in each Fourier coordinate. Its
derivative in the open interval recovers the raw coefficient equation while
the complete state is a continuous sum-norm trajectory.
-/

noncomputable section
open scoped ENNReal unitInterval Topology
open Set MeasureTheory Filter
open RadiiPolynomial.WeightedLp

namespace RadiiPolynomial.Examples.Fourier.ComplexHeat

private theorem hasDerivAt_cexp_times (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
  have hd := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  simpa [Complex.ofRealCLM_apply, mul_comm] using hd.cexp

private theorem continuous_coeff_path (u : Segment State) (k : ℤ) :
    Continuous (fun s : ℝ => coeff (segmentExtend u s) k) :=
  (coeffCLM (𝕜 := ℂ) k : State →L[ℂ] ℂ).continuous.comp (continuous_segmentExtend u)

theorem coeff_heatVolterra (z : ℂ) (hz : 0 ≤ z.re) (w : Segment State) (t : I) (k : ℤ) :
    coeff (volterraMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) w t) k =
      Complex.exp (z * heatSymbol k * (t : ℝ)) *
        ∫ s in 0..(t : ℝ), Complex.exp (-(z * heatSymbol k) * s) * coeff (segmentExtend w s) k := by
  let f := fun s : ℝ => heatSemigroup z hz ((t : ℝ) - s) (segmentExtend w s)
  have hf : Continuous f :=
    (continuous_heatSemigroup z hz).comp (f := fun s : ℝ => ((t : ℝ) - s, segmentExtend w s))
      ((continuous_const.sub continuous_id).prodMk (continuous_segmentExtend w))
  change (coeffCLM (𝕜 := ℂ) k : State →L[ℂ] ℂ) (∫ s in 0..(t : ℝ), f s) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hf.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  change coeff (heatSemigroup z hz ((t : ℝ) - s) (segmentExtend w s)) k = _
  simp only [coeff_heatSemigroup, heatMultiplier, max_eq_right (sub_nonneg.2 hs.2)]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem coeff_mildMap_factor (z : ℂ) (hz : 0 ≤ z.re) (a : State)
    (u : Segment State) (t : I) (k : ℤ) :
    let B := heatBilinear z
    coeff (mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) B a u t) k =
      Complex.exp (z * heatSymbol k * (t : ℝ)) *
        (coeff a k +
          ∫ s in 0..(t : ℝ), Complex.exp (-(z * heatSymbol k) * s) *
            coeff (segmentExtend (quadraticPath B u) s) k) := by
  dsimp only
  change coeff (heatSemigroup z hz t a +
    volterraMap (heatSemigroup z hz) (continuous_heatSemigroup z hz)
      (quadraticPath (heatBilinear z) u) t) k = _
  rw [coeff_add, Pi.add_apply, coeff_heatSemigroup, coeff_heatVolterra, heatMultiplier,
    max_eq_right t.property.1, mul_add]

/-- A fixed point of the mild map satisfies the normalized heat equation in each mode
on the interior of the step. No derivative of the full state in its sum norm is assumed. -/
theorem heatMildStep_deriv (z : ℂ) (hz : 0 ≤ z.re) {a : State} {u : Segment State}
    (hfix : mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a u = u)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    HasDerivAt (fun s : ℝ => coeff (segmentExtend u s) k)
      (z * (heatSymbol k * coeff (segmentExtend u t) k +
        ∑' m : ℤ, coeff (segmentExtend u t) (k - m) * coeff (segmentExtend u t) m)) t := by
  let c : ℂ := z * heatSymbol k
  let B := heatBilinear z
  let q := quadraticPath B u
  let f := fun s : ℝ => Complex.exp (-c * s) * coeff (segmentExtend q s) k
  have hc : Continuous f := (by fun_prop : Continuous (fun s : ℝ => Complex.exp (-c * s))).mul
    (continuous_coeff_path q k)
  have hd := (hasDerivAt_cexp_times c t).mul
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (coeff a k))
  have he (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      Complex.exp (c * s) * (coeff a k + ∫ y in 0..s, f y) = coeff (segmentExtend u s) k := by
    let w : I := ⟨s, ⟨hs.1.le, hs.2.le⟩⟩
    simpa [segmentExtend, projIcc_of_mem zero_le_one w.property, w, c, f, q, B, hfix] using
      (coeff_mildMap_factor z hz a u w k).symm
  have heq : (fun s : ℝ => Complex.exp (c * s) * (coeff a k + ∫ y in 0..s, f y))
      =ᶠ[𝓝 t] (fun s : ℝ => coeff (segmentExtend u s) k) :=
    Filter.Eventually.mono (IsOpen.mem_nhds isOpen_Ioo ht) fun s hs => he s hs
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hmul : Complex.exp (c * t) * Complex.exp (-c * t) = 1 := by
    rw [neg_mul, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  have hquad : coeff (segmentExtend q t) k = z *
      ∑' m : ℤ, coeff (segmentExtend u t) (k - m) * coeff (segmentExtend u t) m :=
    coeff_heatBilinear z _ _ _
  change c * Complex.exp (c * t) * (coeff a k + ∫ y in 0..t, f y) +
      Complex.exp (c * t) * f t = _
  rw [mul_assoc c, he t ht, show f t = Complex.exp (-c * t) * coeff (segmentExtend q t) k by rfl,
    ← mul_assoc, hmul, one_mul, hquad]
  unfold c
  ring

private theorem linear_ode_integrating_factor
    {g f : ℝ → ℂ} {c : ℂ} (hg : Continuous g) (hf : Continuous f)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (c * g t + f t) t) (t : I) :
    g t = Complex.exp (c * (t : ℝ)) *
      (g 0 + ∫ s in 0..(t : ℝ), Complex.exp (-c * s) * f s) := by
  have hD (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (t : ℝ)) :
      HasDerivAt (fun s : ℝ => Complex.exp (-c * s) * g s) (Complex.exp (-c * s) * f s) s := by
    refine ((hasDerivAt_cexp_times (-c) s).mul
      (hderiv s ⟨hs.1, hs.2.trans_le t.property.2⟩)).congr_deriv ?_
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    ((by fun_prop : Continuous (fun s : ℝ => Complex.exp (-c * s))).mul hg).continuousOn hD
    (((by fun_prop : Continuous (fun s : ℝ => Complex.exp (-c * s))).mul hf).intervalIntegrable 0 t)
  rw [hFTC]
  simp only [Pi.mul_apply]
  rw [show Complex.exp (-c * (0 : ℝ)) = 1 by simp, one_mul]
  rw [show g 0 + (Complex.exp (-c * (t : ℝ)) * g t - g 0) =
    Complex.exp (-c * (t : ℝ)) * g t by ring]
  rw [neg_mul, Complex.exp_neg, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- A continuous defect with the exact residual identity bounds the mild-map
displacement. The initial jump is kept separate from the polynomial defect. -/
theorem norm_heatMild_residual_le (z : ℂ) (hz : 0 ≤ z.re) (a : State)
    (p d : Segment State)
    (hDeriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ,
      HasDerivAt (fun s : ℝ => coeff (segmentExtend p s) k)
        (z * heatSymbol k * coeff (segmentExtend p t) k +
          coeff (heatBilinear z (segmentExtend p t) (segmentExtend p t)) k +
          coeff (segmentExtend d t) k) t) :
    ‖mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a p - p‖ ≤
      ‖a - p 0‖ + ‖d‖ := by
  let S := heatSemigroup z hz
  let hS := continuous_heatSemigroup z hz
  let B := heatBilinear z
  let Q := quadraticPath B p
  have hid : p = mildMap S hS B (p 0) p + volterraMap S hS d := by
    apply ContinuousMap.ext
    intro t
    apply WeightedLp.ext_coeff
    funext k
    have h := linear_ode_integrating_factor (continuous_coeff_path p k)
      ((continuous_coeff_path Q k).add (continuous_coeff_path d k)) (c := z * heatSymbol k)
      (fun s hs => by
        convert hDeriv s hs k using 1
        change (z * heatSymbol k * coeff (segmentExtend p s) k +
          (coeff (segmentExtend Q s) k + coeff (segmentExtend d s) k)) = _
        rw [← add_assoc]
        rfl) t
    change coeff (p t) k =
      coeff (mildMap S hS B (p 0) p t + volterraMap S hS d t) k
    simp only [coeff_add, Pi.add_apply, S, B, coeff_mildMap_factor, coeff_heatVolterra]
    have hinteg (w : Segment State) :
        IntervalIntegrable (fun s : ℝ =>
          Complex.exp (-(z * heatSymbol k) * s) * coeff (segmentExtend w s) k) volume 0 t :=
      ((by fun_prop : Continuous fun s : ℝ => Complex.exp (-(z * heatSymbol k) * s)).mul
        (continuous_coeff_path w k)).intervalIntegrable _ _
    have ht : segmentExtend p (t : ℝ) = p t := by
      rw [segmentExtend, projIcc_of_mem zero_le_one t.property]
    have h0 : segmentExtend p 0 = p 0 := by
      rw [segmentExtend, projIcc_of_le_left zero_le_one (le_refl (0 : ℝ))]
      rfl
    rw [ht, h0] at h
    simp only [Pi.add_apply, mul_add] at h ⊢
    rw [intervalIntegral.integral_add (hinteg Q) (hinteg d), mul_add, ← add_assoc] at h
    exact h
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  have hh := congrArg (fun f : Segment State => f t) hid
  change p t = S t (p 0) + volterraMap S hS Q t + volterraMap S hS d t at hh
  change ‖S t a + volterraMap S hS Q t - p t‖ ≤ _
  rw [hh]
  calc
    _ = ‖S t (a - p 0) - volterraMap S hS d t‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖S t (a - p 0)‖ + ‖volterraMap S hS d t‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add
      (((S _).le_opNorm _).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_heatSemigroup_le z hz t)
          (norm_nonneg (a - p 0))))
      (((volterraMap S hS d).norm_coe_le_norm _).trans
        (norm_volterraMap_le S hS (fun t _ => norm_heatSemigroup_le z hz t) d))

end RadiiPolynomial.Examples.Fourier.ComplexHeat
