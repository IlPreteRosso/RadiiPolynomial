import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphSpectrum

/-! The actual physical product in the lifted Whitham residual coordinate. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal FourierTransform Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The complex lifted Fourier spectrum of the physical product. -/
def spectralProduct (m : GraphModel) (u v : GraphState) : ℝ → ℂ :=
  lifted m.lift (conv (graphSpectrum m u) (graphSpectrum m v))

theorem spectralProduct_bound (m : GraphModel) (hm : HasSymbolGap m)
    (hν : 1/4 ≤ m.lift) (u v : GraphState) :
    MemLp (spectralProduct m u v) 2 volume ∧
      lpNorm (spectralProduct m u v) 2 volume ≤ (3/m.gap^2)*‖u‖*‖v‖ := by
  have hν₀ : 0 ≤ m.lift := by linarith
  obtain ⟨huM, huN⟩ := lifted_graphSpectrum m hm u
  obtain ⟨hvM, hvN⟩ := lifted_graphSpectrum m hm v
  have hu₁ := graphSpectrum_integrable m u
  have hv₁ := graphSpectrum_integrable m v
  have huF := (lpNorm_one_of_lifted hν hu₁ huM).trans (mul_le_mul_of_nonneg_left huN (by norm_num))
  have hvF := (lpNorm_one_of_lifted hν hv₁ hvM).trans (mul_le_mul_of_nonneg_left hvN (by norm_num))
  obtain ⟨hs, hsN⟩ := lifted_conv_bound hν₀ hu₁ hv₁ huM hvM
  refine ⟨hs, hsN.trans ?_⟩
  calc
    _ ≤ 2*((3/4*(‖u‖/m.gap))*(‖v‖/m.gap) + (3/4*(‖v‖/m.gap))*(‖u‖/m.gap)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul huF hvN lpNorm_nonneg (mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _) m.gap_pos.le)))
        (mul_le_mul hvF huN lpNorm_nonneg (mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _) m.gap_pos.le)))) (by norm_num)
    _ = _ := by ring

private theorem conv_even {f g : ℝ → ℂ} (hf : (fun x => f (-x)) =ᵐ[volume] f)
    (hg : (fun x => g (-x)) =ᵐ[volume] g) (x : ℝ) :
    conv f g (-x) = conv f g x := by
  have he : conv (fun t => f (-t)) (fun t => g (-t)) = conv f g :=
    convolution_congr (mul ℂ ℂ) hf hg
  calc
    conv f g (-x) = conv (fun t => f (-t)) (fun t => g (-t)) x := by
      change (∫ t, f t*g (-x-t)) = ∫ t, f (-t)*g (-(x-t))
      have hI := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding (fun t => f t*g (-x-t))
      rw [← hI]
      apply integral_congr_ae
      filter_upwards with t

      rw [show -x- -t = -(x-t) by ring]
    _ = _ := congrFun he x

private theorem spectralProduct_even (m : GraphModel) (u v : GraphState) :
    Function.Even (spectralProduct m u v) := by
  intro x
  have hL : lift m.lift (-x) = lift m.lift x := by simp [lift, mul_neg]
  simp only [spectralProduct, lifted, hL, conv_even (graphSpectrum_even m u) (graphSpectrum_even m v)]

private theorem spectralProduct_real (m : GraphModel) (u v : GraphState) (ξ : ℝ) :
    ((spectralProduct m u v ξ).re : ℂ) = spectralProduct m u v ξ := by
  have he (z : GraphState) :
      graphSpectrum m z = fun x => (((z.1 : ℝ → ℝ) x * (m.weight x)⁻¹ : ℝ) : ℂ) :=
    funext fun x => (graphSpectrum_real m z x).symm
  rw [spectralProduct, lifted, he u, he v, conv_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem spectralProduct_fourier (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) :
    spectralProduct m u v = lifted m.lift
      (𝓕 (fun x : ℝ => (graphRealize m u x : ℂ) * (graphRealize m v x : ℂ))) := by
  have hν₀ : 0 ≤ m.lift := by linarith
  have hf := graphSpectrum_integrable m u
  have hg := graphSpectrum_integrable m v
  have hf₂ := memLp_of_lifted hν₀ hf.aestronglyMeasurable (lifted_graphSpectrum m hm u).1
  have hg₂ := memLp_of_lifted hν₀ hg.aestronglyMeasurable (lifted_graphSpectrum m hm v).1
  simp_rw [graphRealize_complex]
  exact congrArg (lifted m.lift) (fourier_inverse_product hf hg hf₂ hg₂).symm

/-- Lifted Fourier product as an element of the complete real even graph coordinate space. -/
def graphProduct (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) : GraphState := by
  let f := fun x => (spectralProduct m u v x).re
  have hf : MemLp f 2 volume := (spectralProduct_bound m hm hν u v).1.re
  let A : SpectralL2 := hf.toLp f
  refine ⟨A, ?_⟩
  change reflectSpectral A - A = 0
  apply sub_eq_zero.2
  let hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  change Lp.compMeasurePreserving (fun x : ℝ => -x) hneg A = A
  unfold A
  rw [Lp.toLp_compMeasurePreserving hf hneg]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun x => congrArg Complex.re (spectralProduct_even m u v x)

theorem graphProduct_coeff (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) :
    (fun ξ => (((graphProduct m hm hν u v).1 : ℝ → ℝ) ξ : ℂ)) =ᵐ[volume]
      spectralProduct m u v := by
  have h : MemLp (fun x => (spectralProduct m u v x).re) 2 volume :=
    (spectralProduct_bound m hm hν u v).1.re
  filter_upwards [h.coeFn_toLp] with ξ hξ
  change (↑(h.toLp (fun x => (spectralProduct m u v x).re) ξ) : ℂ) = _
  rw [hξ, spectralProduct_real]

theorem norm_graphProduct_le (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) : ‖graphProduct m hm hν u v‖ ≤ (3/m.gap^2)*‖u‖*‖v‖ := by
  have h := spectralProduct_bound m hm hν u v
  have hh : lpNorm (fun x => (spectralProduct m u v x).re) 2 volume ≤
      lpNorm (spectralProduct m u v) 2 volume := by
    have ho : lpNorm (fun x => (spectralProduct m u v x).re) 2 volume ≤
        lpNorm (fun x => ‖spectralProduct m u v x‖) 2 volume :=
      lpNorm_mono_real h.1.norm (fun x => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _)
    rw [lpNorm_norm h.1.aestronglyMeasurable] at ho
    exact ho
  change ‖h.1.re.toLp (fun x => (spectralProduct m u v x).re)‖ ≤ _
  rw [Lp.norm_toLp]
  exact hh.trans h.2

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
