import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ConvolvedTail
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PhysicalResidual
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicEnergy
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CoarseVariation

noncomputable section
open MeasureTheory ContinuousLinearMap Set Complex
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem nonzero_period_outside {d x : ℝ} (hd : 0 < d) (hx : x ∈ Ioo (-d) d)
    {j : ℤ} (hj : j ≠ 0) : x+(2*d)*(j : ℝ) ∉ Ioo (-d) d := by
  intro h
  rcases lt_or_gt_of_ne hj with hJ|hJ
  · have hJ' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left hJ' hd.le, h.1, hx.2]
  · have hJ' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith [mul_le_mul_of_nonneg_left hJ' hd.le, h.2, hx.1]

private theorem local_period_error {d : ℝ} (hd : 0 < d) (S L : ℝ → ℂ)
    (hL : ∀ x, x ∉ Ioo (-d) d → L x = 0)
    (hS : ∀ x ∈ Ioo (-d) d, Summable (fun j : ℤ => S (x+(2*d)*(j:ℝ)))) :
    periodError d (fun x => S x+L x) = periodError d S := by
  funext x
  by_cases hx : x ∈ Ioo (-d) d
  · have he : (fun j : ℤ => L (x+(2*d)*(j:ℝ))) = Pi.single (0 : ℤ) (L x) := by
      funext j
      by_cases hj : j=0
      · subst j; simp
      · rw [Pi.single_eq_of_ne hj, hL _ (nonzero_period_outside hd hx hj)]
    have hSum := hasSum_single (f := Pi.single (0 : ℤ) (L x)) 0 (fun j hj => Pi.single_eq_of_ne hj _)
    let U : ℤ → ℂ := fun j => S (x+(2*d)*(j:ℝ))
    let V : ℤ → ℂ := fun j => L (x+(2*d)*(j:ℝ))
    have hV : V = Pi.single (0 : ℤ) (L x) := he
    have h0 : (∑' j : ℤ, Pi.single (0 : ℤ) (L x) j) = L x := by
      simp
    have hU : Summable U := hS x hx
    have hSum' : (∑' j : ℤ, (U j + V j)) = (∑' j : ℤ, U j) + L x := by
      rw [hV,hU.tsum_add hSum.summable,h0]
    unfold periodError periodize
    rw [indicator_of_mem hx,indicator_of_mem hx]
    change S x + L x - (∑' j : ℤ, (U j + V j)) = S x - (∑' j : ℤ, U j)
    rw [hSum',add_sub_add_right_eq_sub]
  · simp [periodError,indicator_of_notMem hx,hL _ hx]

theorem graph_residual_of_localized_data (m : GraphModel) (p : WaveData) (u : GraphState)
    (hu : graphRealize m u = p.center) (hm : HasSymbolGap m)
    (hd : 0 < p.halfWidth) (hp : p.projectionChecks)
    (hν : 0 ≤ m.lift) (hT : 0 ≤ m.surfaceTension)
    (hT' : m.surfaceTension = (p.surfaceTension : ℝ)) (hc : m.speed = (p.speed : ℝ))
    (hrow : ∀ i, liftMode p i = cellLiftSymbol m p.halfWidth i)
    {F : GraphState → GraphState} (hF : EncodesFourierResidual m F)
    {a C Q M : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hexp : Real.exp (-a*p.halfWidth) ≤ 1/1000)
    (D : ResidualKernelData m a C)
    (hJ : (∫ t in Ioo (-(p.halfWidth : ℝ)) p.halfWidth,
      Real.exp (2*a*(t-p.halfWidth))*(twiceInterior p t)^2) ≤ Q)
    (hMass : (∑ i : Fin (2*p.order+1), (WaveData.cosineMultiplicity i.val : ℝ)*
      (finiteResidual p i.val)^2) ≤ M) :
    ‖F u‖ ≤ Real.sqrt ((101/100)*(2/a)*(C^2*(2*p.halfWidth)*Q)) +
      Real.sqrt ((2*p.halfWidth)*M) := by
  let d : ℝ := p.halfWidth
  have hd' : 0 < d := Nat.cast_pos.2 hd
  let S := conv D.kernel (χcomplex p (twiceInterior p))
  let R := lineResidual m p D.kernel
  let L := fun x => -(m.speed:ℂ)*χcomplex p (onceInterior m p) x +
    χcomplex p (squareLiftInterior m p) x
  let Q₀ := C*Real.sqrt (2*d)*Real.sqrt Q
  have hL : ∀ x, x ∉ Ioo (-d) d → L x = 0 := by
    intro x hx
    simp [L,χcomplex,d,indicator_of_notMem hx]
  obtain ⟨hR,hLeft⟩ := convolved_center_exterior ha.le hC hQ p D.kernel D.continuous.measurable D.even D.bound hJ
  have hQ₀ : 0 ≤ Q₀ := by unfold Q₀; positivity
  have hS : Continuous S := continuous_conv_of_memLp_two _ _ D.squareIntegrable
    (χcomplex_memLp p (continuous_twiceInterior p))
  have hGeo : Real.exp (-a*(2*d)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hR2 : MemLp R 2 volume := lineResidual_memLp m p D.integrable
  have hR1 : Integrable R := lineResidual_integrable m p D.integrable
  obtain ⟨hE2,hE⟩ := periodError_norm_sq ha hd' hQ₀ hexp S hS.measurable hR hLeft
  have hEq : periodError d R = periodError d S := by
    have heq : R = fun x => S x+L x := by unfold R S L lineResidual; funext x; abel
    rw [heq]
    apply local_period_error hd' S L hL
    intro x hx
    exact summable_periodize_inside hd' hGeo S hR hLeft hx
  let P := (Ioo (-d) d).indicator (periodize d R)
  have hP : P = R - periodError d S := by
    rw [← hEq]
    funext x
    unfold P periodError
    change _ = R x-(R x-_)
    abel
  have hP₂ : MemLp P 2 volume := hP ▸ hR2.sub hE2
  have hP_cell : MemLp (periodize d R) 2 ((volume : Measure ℝ).restrict (Ioo (-d) d)) :=
    (memLp_indicator_iff_restrict nullMeasurableSet_Ioo).1 hP₂
  have hP_norm : lpNorm P 2 volume ≤ Real.sqrt (2*d*M) := by
    apply periodized_residual_norm_le hd' (2*p.order) hR1 hP_cell (finiteResidual p)
      (fun i hi => finiteResidual_zero_beyond p hi) _ hMass
    intro k
    rw [lineResidual_fourier m p hd hp hT hν hrow D,
      centerLiftedSpectrum_sample m p hd',periodicCenterResidual_readback m p hd' hT' hc hrow]
    rfl
  have hE_norm : lpNorm (periodError d S) 2 volume ≤
      Real.sqrt ((101/100)*(2/a)*(C^2*(2*d)*Q)) := by
    rw [lpNorm_two _ hE2.aestronglyMeasurable]
    apply Real.sqrt_le_sqrt
    have heq : Q₀^2 = C^2*(2*d)*Q := by unfold Q₀; rw [mul_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt hQ]
    exact hE.trans_eq (by rw [heq])
  rw [lineResidual_norm_eq m p u hu hm hν hT hd hp hrow hF D]
  have he : R = periodError d S + P := by
    rw [hP]
    abel
  change lpNorm R 2 volume ≤ _
  rw [he]
  exact (lpNorm_add_le hE2 (by norm_num)).trans (add_le_add hE_norm hP_norm)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
