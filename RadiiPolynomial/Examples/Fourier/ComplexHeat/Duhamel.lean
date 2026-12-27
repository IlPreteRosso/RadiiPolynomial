import RadiiPolynomial.Analysis.Calculus.Duhamel
import RadiiPolynomial.Examples.Fourier.ComplexHeat.FourierMild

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

private theorem duhamel_neg (c b : ℂ) (f : ℝ → ℂ) (t : ℝ) : duhamel (-c) b f t =
    Complex.exp (c * t) * (b + ∫ s in 0..t, Complex.exp (-c * s) * f s) := by
  simp only [duhamel, neg_neg, ← Complex.exp_eq_exp_ℂ, Complex.real_smul, smul_eq_mul, mul_comm]

private theorem coeff_heatVolterra_eq (z : ℂ) (hz : 0 ≤ z.re) (w : Segment State) (t : I) (k : ℤ) :
    coeff (volterraMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) w t) k =
      duhamel (-(z * heatSymbol k)) 0 (fun s => coeff (segmentExtend w s) k) t := by
  rw [coeff_heatVolterra, duhamel_neg, zero_add]

private theorem coeff_mildMap_eq (z : ℂ) (hz : 0 ≤ z.re) (a : State)
    (u : Segment State) (t : I) (k : ℤ) :
    coeff (mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a u t) k =
      duhamel (-(z * heatSymbol k)) (coeff a k)
        (fun s => coeff (segmentExtend (quadraticPath (heatBilinear z) u) s) k) t := by
  change coeff (heatSemigroup z hz t a +
    volterraMap (heatSemigroup z hz) (continuous_heatSemigroup z hz)
      (quadraticPath (heatBilinear z) u) t) k = _
  rw [coeff_add, Pi.add_apply, coeff_heatSemigroup, coeff_heatVolterra, heatMultiplier,
    max_eq_right t.property.1, duhamel_neg, mul_add]

/-- A fixed point of the mild map satisfies the normalized heat equation in each mode
on the interior of the step. No derivative of the full state in its sum norm is assumed. -/
theorem heatMildStep_deriv (z : ℂ) (hz : 0 ≤ z.re) {a : State} {u : Segment State}
    (hfix : mildMap (heatSemigroup z hz) (continuous_heatSemigroup z hz) (heatBilinear z) a u = u)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    HasDerivAt (fun s : ℝ => coeff (segmentExtend u s) k)
      (z * (heatSymbol k * coeff (segmentExtend u t) k +
        ∑' m : ℤ, coeff (segmentExtend u t) (k - m) * coeff (segmentExtend u t) m)) t := by
  let q := quadraticPath (heatBilinear z) u
  have hc := continuous_coeff_path q k
  have h := (eqOn_duhamel_iff (-(z * heatSymbol k)) (b := coeff a k)
    (g := fun s => coeff (segmentExtend u s) k) zero_le_one (hc.intervalIntegrable 0 1)
    hc.continuousOn).1 fun s hs => by
      simpa [segmentExtend, projIcc_of_mem zero_le_one hs, q, hfix] using
        coeff_mildMap_eq z hz a u ⟨s, hs⟩ k
  refine (h.2.2 t ht).congr_deriv ?_
  have hquad : coeff (segmentExtend q t) k = z *
      ∑' m : ℤ, coeff (segmentExtend u t) (k - m) * coeff (segmentExtend u t) m :=
    coeff_heatBilinear z _ _ _
  rw [hquad, smul_eq_mul]
  ring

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
    have hQ := continuous_coeff_path Q k
    have hd := continuous_coeff_path d k
    have h := (eqOn_duhamel_iff (-(z * heatSymbol k)) zero_le_one
      ((hQ.add hd).intervalIntegrable 0 1) (hQ.add hd).continuousOn).2
      ⟨rfl, (continuous_coeff_path p k).continuousOn, fun s hs => by
        refine (hDeriv s hs k).congr_deriv ?_
        change _ + coeff (segmentExtend Q s) k + _ = coeff (segmentExtend Q s) k + _ - _
        rw [smul_eq_mul]
        ring⟩ t.property
    have ht : segmentExtend p (t : ℝ) = p t := by
      rw [segmentExtend, projIcc_of_mem zero_le_one t.property]
    have h0 : segmentExtend p 0 = p 0 := by
      rw [segmentExtend, projIcc_of_le_left zero_le_one (le_refl (0 : ℝ))]
      rfl
    simp only [ht, h0] at h
    change coeff (p t) k = coeff (mildMap S hS B (p 0) p t + volterraMap S hS d t) k
    rw [coeff_add, Pi.add_apply, coeff_mildMap_eq, coeff_heatVolterra_eq, h, ← sub_eq_iff_eq_add,
      duhamel_sub _ _ _ ((hQ.add hd).intervalIntegrable 0 t) (hd.intervalIntegrable 0 t)]
    simp only [sub_zero, Pi.add_apply, add_sub_cancel_right]
    rfl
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
