import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphProduct
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The lifted physical product is a bounded bilinear map on the real graph carrier. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ENNReal FourierTransform Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem eq_graph_of_coeff {u v : GraphState}
    (h : (fun ξ => (((u.1 : ℝ → ℝ) ξ) : ℂ)) =ᵐ[volume] (fun ξ => (((v.1 : ℝ → ℝ) ξ) : ℂ))) :
    u = v := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h] with ξ hξ
  exact_mod_cast hξ

theorem graph_coeff_add (u v : GraphState) :
    (fun ξ => (((u+v).1 : ℝ → ℝ) ξ : ℂ)) =ᵐ[volume]
      fun ξ => (((u.1 : ℝ → ℝ) ξ) : ℂ) + (((v.1 : ℝ → ℝ) ξ) : ℂ) := by
  filter_upwards [Lp.coeFn_add u.1 v.1] with ξ hξ
  change (↑((u.1+v.1 : SpectralL2) ξ) : ℂ) = _
  rw [show (u.1+v.1 : SpectralL2) ξ = u.1 ξ+v.1 ξ from hξ, Complex.ofReal_add]

theorem graph_coeff_smul (c : ℝ) (u : GraphState) :
    (fun ξ => (((c•u).1 : ℝ → ℝ) ξ : ℂ)) =ᵐ[volume]
      fun ξ => (c : ℂ) * (((u.1 : ℝ → ℝ) ξ) : ℂ) := by
  filter_upwards [Lp.coeFn_smul c u.1] with ξ hξ
  change (↑((c • u.1 : SpectralL2) ξ) : ℂ) = _
  rw [show (c • u.1 : SpectralL2) ξ = c*u.1 ξ from hξ, Complex.ofReal_mul]

private theorem graphSpectrum_add (m : GraphModel) (u v : GraphState) :
    graphSpectrum m (u+v) =ᵐ[volume] graphSpectrum m u + graphSpectrum m v := by
  filter_upwards [graph_coeff_add u v] with ξ hξ
  change (↑(((u+v).1 : ℝ → ℝ) ξ) : ℂ) * (↑((m.weight ξ)⁻¹) : ℂ) =
    graphSpectrum m u ξ + graphSpectrum m v ξ
  rw [hξ]
  simp only [graphSpectrum, add_mul]

private theorem graphSpectrum_smul (m : GraphModel) (c : ℝ) (u : GraphState) :
    graphSpectrum m (c•u) =ᵐ[volume] (c : ℂ) • graphSpectrum m u := by
  filter_upwards [graph_coeff_smul c u] with ξ hξ
  change (↑(((c•u).1 : ℝ → ℝ) ξ) : ℂ) * (↑((m.weight ξ)⁻¹) : ℂ) =
    (c : ℂ)*graphSpectrum m u ξ
  rw [hξ]
  simp only [graphSpectrum, mul_assoc]

private theorem spectralProduct_add_left (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (a b v : GraphState) :
    spectralProduct m (a+b) v = spectralProduct m a v + spectralProduct m b v := by
  have hν₀ : 0 ≤ m.lift := by linarith
  have h2 (u : GraphState) : MemLp (graphSpectrum m u) 2 volume :=
    memLp_of_lifted hν₀ (graphSpectrum_asm m u) (lifted_graphSpectrum m hm u).1
  have he := convolution_congr (mul ℂ ℂ) (graphSpectrum_add m a b)
    (Filter.EventuallyEq.rfl : graphSpectrum m v =ᵐ[volume] graphSpectrum m v)
  have ha := ConvolutionExists.of_memLp_memLp (L := mul ℂ ℂ) (h2 a) (h2 v)
  have hb := ConvolutionExists.of_memLp_memLp (L := mul ℂ ℂ) (h2 b) (h2 v)
  funext x
  simp only [spectralProduct, lifted, he, ha.add_distrib hb, Pi.add_apply, mul_add]

private theorem spectralProduct_smul_left (m : GraphModel) (c : ℝ) (u v : GraphState) :
    spectralProduct m (c•u) v = (c : ℂ) • spectralProduct m u v := by
  have he := convolution_congr (mul ℂ ℂ) (graphSpectrum_smul m c u)
    (Filter.EventuallyEq.rfl : graphSpectrum m v =ᵐ[volume] graphSpectrum m v)
  funext x
  simp only [spectralProduct, lifted, he, smul_convolution, Pi.smul_apply, smul_eq_mul]
  ring

theorem graphProduct_comm (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) : graphProduct m hm hν u v = graphProduct m hm hν v u := by
  apply eq_graph_of_coeff
  filter_upwards [graphProduct_coeff m hm hν u v, graphProduct_coeff m hm hν v u] with x hx hy
  rw [hx, hy, spectralProduct, spectralProduct, conv_comm]

private theorem graphProduct_add_left (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (a b v : GraphState) :
    graphProduct m hm hν (a+b) v = graphProduct m hm hν a v + graphProduct m hm hν b v := by
  apply eq_graph_of_coeff
  filter_upwards [graphProduct_coeff m hm hν (a+b) v, graphProduct_coeff m hm hν a v,
    graphProduct_coeff m hm hν b v, graph_coeff_add (graphProduct m hm hν a v) (graphProduct m hm hν b v)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃, spectralProduct_add_left m hm hν]
  rfl

private theorem graphProduct_smul_left (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (c : ℝ) (u v : GraphState) :
    graphProduct m hm hν (c•u) v = c • graphProduct m hm hν u v := by
  apply eq_graph_of_coeff
  filter_upwards [graphProduct_coeff m hm hν (c•u) v, graphProduct_coeff m hm hν u v,
      graph_coeff_smul c (graphProduct m hm hν u v)] with x h₁ h₂ h₃
  rw [h₁, h₃, h₂, spectralProduct_smul_left]
  rfl

/-- Bounded bilinear product, with the Sobolev lift placed on the output. -/
def graphProductCLM (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift) :
    GraphState →L[ℝ] GraphState →L[ℝ] GraphState :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (graphProduct m hm hν)
    (graphProduct_add_left m hm hν) (graphProduct_smul_left m hm hν)
    (fun u a b => by
      simpa only [graphProduct_comm m hm hν u] using graphProduct_add_left m hm hν a b u)
    (fun c u v => by
      simpa only [graphProduct_comm m hm hν u] using graphProduct_smul_left m hm hν c v u))
    (3/m.gap^2) (norm_graphProduct_le m hm hν)

theorem graphProductCLM_bound (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) : ‖graphProductCLM m hm hν u v‖ ≤ (3/m.gap^2)*‖u‖*‖v‖ :=
  norm_graphProduct_le m hm hν u v

theorem graphProductCLM_fourier (m : GraphModel) (hm : HasSymbolGap m) (hν : 1/4 ≤ m.lift)
    (u v : GraphState) :
    (fun ξ => ((((graphProductCLM m hm hν u v).1 : ℝ → ℝ) ξ) : ℂ)) =ᵐ[volume]
      lifted m.lift (𝓕 (fun x : ℝ => (graphRealize m u x : ℂ)*(graphRealize m v x : ℂ))) := by
  rw [← spectralProduct_fourier m hm hν u v]
  exact graphProduct_coeff m hm hν u v

def gravity_product : GraphState →L[ℝ] GraphState →L[ℝ] GraphState :=
  graphProductCLM gravityModel gravity_hasSymbolGap gravity_lift_lower

def capillary_product : GraphState →L[ℝ] GraphState →L[ℝ] GraphState :=
  graphProductCLM capillaryModel capillary_hasSymbolGap capillary_lift_lower

theorem gravity_product_bound (u v : GraphState) :
    ‖gravity_product u v‖ ≤ (300 : ℝ)*‖u‖*‖v‖ := by
  rw [← (show (3:ℝ)/gravityModel.gap^2 = 300 by norm_num [gravityModel])]
  exact graphProductCLM_bound gravityModel gravity_hasSymbolGap gravity_lift_lower u v

theorem capillary_product_bound (u v : GraphState) :
    ‖capillary_product u v‖ ≤ (75 : ℝ)*‖u‖*‖v‖ := by
  rw [← (show (3:ℝ)/capillaryModel.gap^2 = 75 by norm_num [capillaryModel])]
  exact graphProductCLM_bound capillaryModel capillary_hasSymbolGap capillary_lift_lower u v

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
