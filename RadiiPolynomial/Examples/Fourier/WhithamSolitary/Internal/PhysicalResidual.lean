import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LiftProfiles
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelData

/-! Exact physical decomposition of the lifted, real-line center residual. -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped FourierTransform ENNReal Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def lineResidual (m : GraphModel) (p : WaveData) (K : ℝ → ℂ) (x : ℝ) : ℂ :=
  conv K (χcomplex p (twiceInterior p)) x +
    -(m.speed:ℂ)*χcomplex p (onceInterior m p) x +
    χcomplex p (squareLiftInterior m p) x

theorem continuous_twiceInterior (p : WaveData) : Continuous (twiceInterior p) := by
  unfold twiceInterior cellCos
  fun_prop

theorem continuous_onceInterior (m : GraphModel) (p : WaveData) : Continuous (onceInterior m p) := by
  unfold onceInterior interiorCenter centerSecond cosineTable
  fun_prop

theorem continuous_squareLiftInterior (m : GraphModel) (p : WaveData) : Continuous (squareLiftInterior m p) := by
  unfold squareLiftInterior centerSquareSecond interiorCenter centerSecond centerSlope cosineTable cosineSlope
  fun_prop

private theorem fourier_linear_complex (c s : ℂ) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x => c*f x+s*g x) ξ = c*𝓕 f ξ+s*𝓕 g ξ := by
  let P := fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I)
  let F := fun x => P x*f x
  let G := fun x => P x*g x
  have hP : Continuous P := by unfold P; fun_prop
  have hn (x : ℝ) : ‖P x‖ = 1 := by simp [P,Complex.norm_exp,Complex.mul_re]
  have hF : Integrable F := hf.bdd_mul (c:=1) hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hn x).le)
  have hG : Integrable G := hg.bdd_mul (c:=1) hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (hn x).le)
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  change (∫ x, P x*(c*f x+s*g x)) = c*(∫ x, F x)+s*(∫ x, G x)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hF.const_mul _) (hG.const_mul _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  unfold F G
  ring

theorem kernel_centerAction_integrable (p : WaveData) {K : ℝ → ℂ} (hK : Integrable K) :
    Integrable (conv K (χcomplex p (twiceInterior p))) :=
  (hK.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
    (χcomplex_integrable p (continuous_twiceInterior p))).integral_prod_left

theorem lineResidual_integrable (m : GraphModel) (p : WaveData) {K : ℝ → ℂ} (hK : Integrable K) :
    Integrable (lineResidual m p K) :=
  ((kernel_centerAction_integrable p hK).add
    ((χcomplex_integrable p (continuous_onceInterior m p)).const_mul _)).add
      (χcomplex_integrable p (continuous_squareLiftInterior m p))

theorem lineResidual_memLp (m : GraphModel) (p : WaveData) {K : ℝ → ℂ} (hK : Integrable K) :
    MemLp (lineResidual m p K) 2 volume :=
  ((((young K _ hK (χcomplex_memLp p (continuous_twiceInterior p))).1).add
    ((χcomplex_memLp p (continuous_onceInterior m p)).const_mul _))).add
      (χcomplex_memLp p (continuous_squareLiftInterior m p))

theorem lineResidual_fourier (m : GraphModel) (p : WaveData) (hd : 0 < p.halfWidth)
    (hp : p.projectionChecks) (hT : 0 ≤ m.surfaceTension) (hν : 0 ≤ m.lift)
    (hrow : ∀ i, liftMode p i = cellLiftSymbol m p.halfWidth i)
    {a C : ℝ} (D : ResidualKernelData m a C) :
    𝓕 (lineResidual m p D.kernel) = centerLiftedSpectrum m p := by
  funext ξ
  let f := conv D.kernel (χcomplex p (twiceInterior p))
  let g := χcomplex p (onceInterior m p)
  let h := χcomplex p (squareLiftInterior m p)
  have hF : Integrable f := kernel_centerAction_integrable p D.integrable
  have hG : Integrable g := χcomplex_integrable p (continuous_onceInterior m p)
  have hH : Integrable h := χcomplex_integrable p (continuous_squareLiftInterior m p)
  have h₁ := fourier_linear_complex (1:ℂ) (1:ℂ) (hF.add (hG.const_mul (-(m.speed : ℂ)))) hH ξ
  have h₂ := fourier_linear_complex (1:ℂ) (-(m.speed : ℂ)) hF hG ξ
  simp only [one_mul] at h₁ h₂
  change 𝓕 (fun x => (f x+ -(m.speed:ℂ)*g x)+h x) ξ =
    𝓕 (fun x => f x+ -(m.speed:ℂ)*g x) ξ + 𝓕 h ξ at h₁
  change 𝓕 (fun x => (f x+ -(m.speed:ℂ)*g x)+h x) ξ = _
  rw [h₁,h₂]
  have hConv := Real.fourier_mul_convolution_eq D.integrable
    (χcomplex_integrable p (continuous_twiceInterior p)) ξ
  change 𝓕 f ξ = 𝓕 D.kernel ξ * 𝓕 (χcomplex p (twiceInterior p)) ξ at hConv
  rw [hConv,D.fourier,angularSymbol_eq m hT,twice_lift_fourier m p hd hp hrow]
  change _ + -(m.speed:ℂ)*𝓕 (χcomplex p (onceInterior m p)) ξ +
      𝓕 (χcomplex p (squareLiftInterior m p)) ξ = _
  rw [once_lift_fourier m p hd hp,square_lift_fourier m p hd hp]
  have hp' : 0 < RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ := by unfold RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift; positivity
  have hL : (RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph.lift m.lift ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp'.ne'
  unfold centerLiftedSpectrum
  push_cast
  field_simp
  ring

theorem lineResidual_norm_eq (m : GraphModel) (p : WaveData) (u : GraphState)
    (hu : graphRealize m u = p.center)
    (hm : HasSymbolGap m) (hν : 0 ≤ m.lift) (hT : 0 ≤ m.surfaceTension)
    (hd : 0 < p.halfWidth) (hp : p.projectionChecks)
    (hrow : ∀ i, liftMode p i = cellLiftSymbol m p.halfWidth i)
    {F : GraphState → GraphState} (hF : EncodesFourierResidual m F)
    {a C : ℝ} (D : ResidualKernelData m a C) :
    ‖F u‖ = lpNorm (lineResidual m p D.kernel) 2 volume := by
  let R := lineResidual m p D.kernel
  let h₂ := lineResidual_memLp m p D.integrable
  let r : ComplexL2 := h₂.toLp R
  have he := forward_fourier_ae_L2 (lineResidual_integrable m p D.integrable) h₂
  rw [lineResidual_fourier m p hd hp hT hν hrow D] at he
  have hRep := residual_center_coeff m hm hν p u hu F hF
  have hh : embedL2 (F u).1 = 𝓕 r :=
    Lp.ext ((embedL2_ae _).trans (hRep.trans he))
  calc
    _ = ‖embedL2 (F u).1‖ := (norm_embedL2 _).symm
    _ = ‖𝓕 r‖ := congrArg norm hh
    _ = ‖r‖ := Lp.norm_fourier_eq _
    _ = _ := Lp.norm_toLp _ _

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
