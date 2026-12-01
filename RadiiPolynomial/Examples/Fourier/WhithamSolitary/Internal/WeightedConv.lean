import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LiftWeight

/-!
Split the Sobolev lift between the input frequencies, then apply Young in
the two orientations. The output is the lifted continuous Fourier convolution.
-/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def lifted (ν : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (lift ν x : ℂ) * f x

lemma norm_lifted {ν : ℝ} (hν : 0 ≤ ν) (f : ℝ → ℂ) (x : ℝ) :
    ‖lifted ν f x‖ = lift ν x * ‖f x‖ := by
  simp [lifted, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lift_pos hν x)]

lemma one_le_lift {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) : 1 ≤ lift ν x := by
  unfold lift
  exact le_add_of_nonneg_right (by positivity)

lemma memLp_of_lifted {ν : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : MemLp (lifted ν f) 2 volume) : MemLp f 2 volume := by
  apply h.of_le hf
  filter_upwards with x
  rw [norm_lifted hν]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_lift hν x) (norm_nonneg _)

theorem lpNorm_one_of_lifted {ν : ℝ} (hν : 1/4 ≤ ν) {f : ℝ → ℂ}
    (hf : Integrable f) (hL : MemLp (lifted ν f) 2 volume) :
    lpNorm f 1 volume ≤ (3/4)*lpNorm (lifted ν f) 2 volume := by
  obtain ⟨hm, hnorm⟩ := lift_reciprocal_norm hν
  have he (x : ℝ) : lifted ν f x * ((lift ν x : ℂ)⁻¹) = f x := by
    have hx : (lift ν x : ℂ) ≠ 0 := by
      exact_mod_cast (lift_pos (by linarith) x).ne'
    unfold lifted
    rw [mul_comm _ (f x), mul_assoc, mul_inv_cancel₀ hx, mul_one]
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hh := integral_mul_norm_le_Lp_mul_Lq hp (by simpa using hL) (by simpa using hm)
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  calc
    _ = ∫ x, ‖lifted ν f x‖ * ‖((lift ν x : ℂ)⁻¹)‖ := by
      simp only [← norm_mul, he]
    _ ≤ lpNorm (lifted ν f) 2 volume * lpNorm (fun x => ((lift ν x)⁻¹ : ℂ)) 2 volume := by
      rw [lpNorm_two _ hL.aestronglyMeasurable, lpNorm_two _ hm.aestronglyMeasurable]
      exact hh
    _ ≤ _ := by
      rw [mul_comm (3/4)]
      exact mul_le_mul_of_nonneg_left hnorm lpNorm_nonneg

abbrev mag (f : ℝ → ℂ) : ℝ → ℂ := fun x => (‖f x‖ : ℂ)

theorem mag_norm_eq {p : ℝ≥0∞} {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    lpNorm (mag f) p volume = lpNorm f p volume := by
  unfold lpNorm
  congr 1
  apply eLpNorm_congr_enorm_ae
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.norm) hf
  exact Filter.Eventually.of_forall fun x => by
    simp only [enorm_eq_nnnorm]
    congr 1
    apply NNReal.eq
    simp

theorem conv_ofReal (f g : ℝ → ℝ) (x : ℝ) :
    conv (fun y => (f y : ℂ)) (fun y => (g y : ℂ)) x = Complex.ofReal (∫ y : ℝ, f y * g (x-y)) := by
  change (∫ y, (f y : ℂ)*(g (x-y) : ℂ)) = _
  simp only [← Complex.ofReal_mul, integral_complex_ofReal]

theorem conv_comm (f g : ℝ → ℂ) : conv f g = conv g f := by
  funext x
  change (∫ y, f y*g (x-y)) = ∫ y, g y*f (x-y)
  rw [← integral_sub_left_eq_self (fun y => f y * g (x-y)) volume x]
  simp [mul_comm]

/-- The ν-split applied to the actual convolution, quantified in the lifted
Sobolev output norm. -/
theorem lifted_conv_bound {ν : ℝ} (hν : 0 ≤ ν) {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hfL : MemLp (lifted ν f) 2 volume)
    (hgL : MemLp (lifted ν g) 2 volume) :
    MemLp (lifted ν (conv f g)) 2 volume ∧
      lpNorm (lifted ν (conv f g)) 2 volume ≤
        2*(lpNorm f 1 volume*lpNorm (lifted ν g) 2 volume +
           lpNorm g 1 volume*lpNorm (lifted ν f) 2 volume) := by
  have hf₂ := memLp_of_lifted hν hf.aestronglyMeasurable hfL
  have hg₂ := memLp_of_lifted hν hg.aestronglyMeasurable hgL
  let u := conv (mag f) (mag (lifted ν g))
  let v := conv (mag g) (mag (lifted ν f))
  have hY₁ := young (mag f) (mag (lifted ν g))
    (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hf.norm).ofReal))
    hgL.norm.ofReal
  have hY₂ := young (mag g) (mag (lifted ν f))
    (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hg.norm).ofReal))
    hfL.norm.ofReal
  have hmemU : MemLp u 2 volume := hY₁.1
  have hmemV : MemLp v 2 volume := hY₂.1
  have hu (x : ℝ) : ‖u x‖ = ∫ y, ‖f y‖ * ‖lifted ν g (x-y)‖ := by
    unfold u mag
    rw [conv_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  have hv (x : ℝ) : ‖v x‖ = ∫ y, ‖lifted ν f y‖ * ‖g (x-y)‖ := by
    unfold v
    rw [conv_comm, show mag (lifted ν f) = (fun y => (‖lifted ν f y‖ : ℂ)) by rfl,
      show mag g = (fun y => (‖g y‖ : ℂ)) by rfl,
      conv_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  have hInt (a b : ℝ → ℂ) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) (x : ℝ) :
      Integrable (fun y => ‖a y‖ * ‖b (x-y)‖) :=
    ha.norm.integrable_mul (hb.norm.comp_measurePreserving (volume.measurePreserving_sub_left x))
  have hpoint (x : ℝ) : ‖lifted ν (conv f g) x‖ ≤ 2*(‖u x‖+‖v x‖) := by
    rw [norm_lifted hν, hu, hv]
    have hConv : ‖conv f g x‖ ≤ ∫ y, ‖f y‖ * ‖g (x-y)‖ := by
      change ‖(∫ y : ℝ, f y*g (x-y))‖ ≤ _
      simpa only [norm_mul] using
        (norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) (fun y => f y*g (x-y)))
    calc
      _ ≤ lift ν x * ∫ y, ‖f y‖*‖g (x-y)‖ :=
        mul_le_mul_of_nonneg_left hConv (lift_pos hν _).le
      _ = ∫ y, lift ν x*(‖f y‖*‖g (x-y)‖) := by rw [integral_const_mul]
      _ ≤ ∫ y, 2*(‖f y‖*‖lifted ν g (x-y)‖)+2*(‖lifted ν f y‖*‖g (x-y)‖) := by
        refine integral_mono ((hInt f g hf₂ hg₂ x).const_mul _)
          (((hInt f _ hf₂ hgL x).const_mul 2).add ((hInt _ g hfL hg₂ x).const_mul 2)) ?_
        intro y
        dsimp only
        rw [norm_lifted hν, norm_lifted hν]
        have hh := mul_le_mul_of_nonneg_right (lift_split hν x y)
          (mul_nonneg (norm_nonneg (f y)) (norm_nonneg (g (x-y))))
        convert hh using 1; ring
      _ = _ := by
        rw [integral_add ((hInt f _ hf₂ hgL x).const_mul 2) ((hInt _ g hfL hg₂ x).const_mul 2)]
        simp only [integral_const_mul]
        ring
  let M := fun x : ℝ => 2*(‖u x‖+‖v x‖)
  have hM : MemLp M 2 volume := (hmemU.norm.add hmemV.norm).const_mul 2
  have hm : AEStronglyMeasurable (lifted ν (conv f g)) volume := by
    have hL : Continuous (fun x => (lift ν x : ℂ)) := by unfold lift; fun_prop
    exact hL.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.convolution (mul ℂ ℂ) hg.aestronglyMeasurable)
  refine ⟨hM.mono' hm (Filter.Eventually.of_forall hpoint), ?_⟩
  have hLast : lpNorm M 2 volume ≤ 2*(lpNorm u 2 volume + lpNorm v 2 volume) := by
    unfold M
    rw [show (fun x : ℝ => 2*(‖u x‖+‖v x‖)) =
      (2:ℝ) • ((fun x : ℝ => ‖u x‖)+(fun x : ℝ => ‖v x‖)) by rfl, lpNorm_const_smul]
    simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [lpNorm_norm hmemU.aestronglyMeasurable,
      lpNorm_norm hmemV.aestronglyMeasurable] using
      (lpNorm_add_le (g := fun x => ‖v x‖) hmemU.norm (by norm_num))
  have huN : lpNorm u 2 volume ≤ lpNorm f 1 volume*lpNorm (lifted ν g) 2 volume := by
    simpa only [mag_norm_eq hf.aestronglyMeasurable, mag_norm_eq hgL.aestronglyMeasurable] using hY₁.2
  have hvN : lpNorm v 2 volume ≤ lpNorm g 1 volume*lpNorm (lifted ν f) 2 volume := by
    simpa only [mag_norm_eq hg.aestronglyMeasurable, mag_norm_eq hfL.aestronglyMeasurable] using hY₂.2
  exact ((lpNorm_mono_real hM hpoint).trans hLast).trans
    (mul_le_mul_of_nonneg_left (add_le_add huN hvN) (by norm_num))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
