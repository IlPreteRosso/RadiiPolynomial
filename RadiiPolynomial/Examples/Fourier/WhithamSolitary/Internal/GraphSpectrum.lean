import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FourierProduct
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.WeightedConv
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GraphCenter

/-! Fourier inputs of a real even Whitham graph state. -/

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform ComplexConjugate

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def HasSymbolGap (m : GraphModel) : Prop :=
  ∀ q : ℝ, m.gap ≤ |whithamSymbol m.surfaceTension q - m.speed|

theorem gravity_hasSymbolGap : HasSymbolGap gravityModel := gravity_gap
theorem capillary_hasSymbolGap : HasSymbolGap capillaryModel := capillary_gap

theorem gravity_lift_lower : (1/4 : ℝ) ≤ gravityModel.lift := by
  change (1/4 : ℝ) ≤ 4/Real.pi^2
  rw [le_div_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
  nlinarith

theorem capillary_lift_lower : (1/4 : ℝ) ≤ capillaryModel.lift := by
  change (1/4 : ℝ) ≤ 3
  norm_num

theorem graphSpectrum_even (m : GraphModel) (u : GraphState) :
    (fun x => graphSpectrum m u (-x)) =ᵐ[volume] graphSpectrum m u := by
  filter_upwards [graphState_even u] with x hx
  simp [graphSpectrum, m.weight_even x, hx]

theorem graphSpectrum_real (m : GraphModel) (u : GraphState) (x : ℝ) :
    (↑((u.1 : ℝ → ℝ) x * (m.weight x)⁻¹) : ℂ) = graphSpectrum m u x := by
  simp [graphSpectrum]

theorem graphSpectrum_asm (m : GraphModel) (u : GraphState) :
    AEStronglyMeasurable (graphSpectrum m u) volume :=
  (graphSpectrum_integrable m u).aestronglyMeasurable

private theorem fourier_conj_of_real {f : ℝ → ℂ}
    (hR : ∀ x, conj (f x) = f x) (ξ : ℝ) : conj (𝓕 f ξ) = 𝓕⁻ f ξ := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  congr 1
  funext x
  simp only [smul_eq_mul, map_mul, hR, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

theorem graphRealize_complex (m : GraphModel) (u : GraphState) (ξ : ℝ) :
    (graphRealize m u ξ : ℂ) = 𝓕⁻ (graphSpectrum m u) ξ := by
  let f := graphSpectrum m u
  have hR (x : ℝ) : conj (f x) = f x := by
    change conj (graphSpectrum m u x) = graphSpectrum m u x
    rw [← graphSpectrum_real m u x, Complex.conj_ofReal]
  have hEven : 𝓕⁻ f ξ = 𝓕 f ξ := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact Real.fourier_congr_ae (graphSpectrum_even m u) ξ
  have hC : conj (𝓕⁻ f ξ) = 𝓕⁻ f ξ := by
    calc
      conj (𝓕⁻ f ξ) = conj (𝓕 f ξ) := congrArg _ hEven
      _ = _ := fourier_conj_of_real hR ξ
  have him := congrArg Complex.im hC
  rw [Complex.conj_im] at him
  apply Complex.ext
  · simp [graphRealize]
  · simp only [Complex.ofReal_im]
    linarith

theorem lifted_graphSpectrum (m : GraphModel) (hm : HasSymbolGap m)
    (u : GraphState) :
    MemLp (lifted m.lift (graphSpectrum m u)) 2 volume ∧
      lpNorm (lifted m.lift (graphSpectrum m u)) 2 volume ≤ ‖u‖ / m.gap := by
  let X := lifted m.lift (graphSpectrum m u)
  let B := fun ξ : ℝ => m.gap⁻¹*‖(u.1 : ℝ → ℝ) ξ‖
  have hBd : MemLp B 2 volume := (Lp.memLp u.1).norm.const_mul _
  have hmeas : AEStronglyMeasurable X volume := by
    have hm₀ : Continuous (fun x => (lift m.lift x : ℂ)) := by unfold lift; fun_prop
    exact hm₀.aestronglyMeasurable.mul (graphSpectrum_asm _ _)
  have hpoint (ξ : ℝ) : ‖X ξ‖ ≤ B ξ := by
    let q := 2*Real.pi*ξ
    have h := graphSpectrum_weighted m u ξ
    have hWeq : m.weight ξ = |whithamSymbol m.surfaceTension q - m.speed| * lift m.lift ξ := rfl
    have he : Complex.ofReal (|whithamSymbol m.surfaceTension q - m.speed|) * X ξ =
        ((u.1 : ℝ → ℝ) ξ : ℂ) := by
      rw [← h]
      simp only [X, lifted, ← mul_assoc, ← Complex.ofReal_mul, hWeq]
    have hr := congrArg (fun z : ℂ => ‖z‖) he
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs] at hr
    have ho := mul_le_mul_of_nonneg_right (hm q) (norm_nonneg (X ξ))
    rw [hr] at ho
    change ‖X ξ‖ ≤ m.gap⁻¹ * ‖(u.1 : ℝ → ℝ) ξ‖
    rw [← div_eq_inv_mul, le_div_iff₀ m.gap_pos, mul_comm]
    simpa [Real.norm_eq_abs] using ho
  have hBm : lpNorm B 2 volume = ‖u‖ / m.gap := by
    rw [show B = m.gap⁻¹ • (fun ξ => ‖(u.1 : ℝ → ℝ) ξ‖) by rfl, lpNorm_const_smul]
    simp only [coe_nnnorm, Real.norm_eq_abs (m.gap⁻¹), abs_of_pos (inv_pos.2 m.gap_pos),
      lpNorm_norm (Lp.memLp u.1).aestronglyMeasurable]
    rw [show lpNorm (u.1 : ℝ → ℝ) 2 volume = ‖u‖ from (Lp.norm_def u.1).symm,
      div_eq_inv_mul]
  exact ⟨hBd.mono' hmeas (Filter.Eventually.of_forall hpoint), (lpNorm_mono_real hBd hpoint).trans_eq hBm⟩

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
