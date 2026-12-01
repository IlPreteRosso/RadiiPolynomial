import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ZerothLocalization
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.KernelBound

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def exponentialMoment (a d : ℝ) (v : ℝ → ℂ) : ℝ :=
  ∫ x in Ioo (-d) d, Real.exp (2*a*(x-d))*‖v x‖^2

theorem derivativeEdgeMass_integral_le {a d C : ℝ}
    (v : ℝ → ℂ) (hv : Continuous v) (he : Function.Even (fun x => ‖v x‖)) :
    (∫ x in Ioo (-d) d, ‖v x‖^2*(derivativeEdgeMass a d C x)^2) ≤
      4*C^2*(exponentialMoment a d v) := by
  let u := fun x : ℝ => Real.exp (a*(x-d))
  let w := fun x : ℝ => Real.exp (-a*(x+d))
  let Wpos := fun x : ℝ => (u x)^2*‖v x‖^2
  let Wneg := fun x : ℝ => (w x)^2*‖v x‖^2
  have hU : IntegrableOn Wpos (Ioo (-d) d) :=
    (show Continuous Wpos by unfold Wpos u; fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hW : IntegrableOn Wneg (Ioo (-d) d) :=
    (show Continuous Wneg by unfold Wneg w; fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hb : IntegrableOn (fun x => ‖v x‖^2*(derivativeEdgeMass a d C x)^2) (Ioo (-d) d) :=
    (show Continuous (fun x => ‖v x‖^2*(derivativeEdgeMass a d C x)^2) by
      unfold derivativeEdgeMass
      fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hP (x : ℝ) : ‖v x‖^2*(derivativeEdgeMass a d C x)^2 ≤ 2*C^2*(Wpos x+Wneg x) := by
    have hE : (u x+w x)^2 ≤ 2*((u x)^2+(w x)^2) := by nlinarith [sq_nonneg (u x-w x)]
    have hN := mul_le_mul_of_nonneg_left hE (show 0 ≤ (‖v x‖)^2*C^2 by positivity)
    unfold Wpos Wneg derivativeEdgeMass
    change ‖v x‖^2*(C*(u x+w x))^2 ≤ _
    calc
      _ = (‖v x‖^2*C^2)*(u x+w x)^2 := by ring
      _ ≤ (‖v x‖^2*C^2)*(2*((u x)^2+(w x)^2)) := hN
      _ = _ := by ring
  have hs : (fun x : ℝ => -x) ⁻¹' Ioo (-d) d = Ioo (-d) d := by
    ext x
    change (-d < -x ∧ -x < d) ↔ (-d < x ∧ x < d)
    constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
  have hFlip : (∫ x in Ioo (-d) d, Wneg x) = ∫ x in Ioo (-d) d, Wpos x := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding Wpos (Ioo (-d) d)
    rw [hs] at h
    have hE (x : ℝ) : Wpos (-x) = Wneg x := by
      unfold Wpos Wneg u w
      have h := he x
      change ‖v (-x)‖ = ‖v x‖ at h
      rw [h,show a*(-x-d) = -a*(x+d) by ring]
    simpa only [hE] using h
  have hU0 : (∫ x in Ioo (-d) d, Wpos x) = exponentialMoment a d v := by
    unfold exponentialMoment
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    unfold Wpos u
    rw [pow_two (Real.exp _),← Real.exp_add]
    congr 2
    ring
  have hsum : IntegrableOn (fun x => Wpos x+Wneg x) (Ioo (-d) d) := hU.add hW
  refine (setIntegral_mono_on hb (hsum.const_mul _) measurableSet_Ioo (fun x _ => hP x)).trans_eq ?_
  rw [integral_const_mul,integral_add hU hW,hFlip,hU0]
  ring

theorem derivativeKernel_moment_bound {a d C : ℝ} (ha : 0 < a) (hd : 0 < d) (hC : 0 ≤ C)
    (hexp : Real.exp (-a*d) ≤ 1/1000)
    (K v : ℝ → ℂ) (hK : Measurable K) (hv : Continuous v) (he : Function.Even (fun x => ‖v x‖))
    (hdecay : ∀ s, ‖K s‖ ≤ C*Real.exp (-a*|s|)) :
    MemLp (derivativeErrorKernel d K v) 2 ((volume : Measure ℝ).prod volume) ∧
      (∫ xy, ‖derivativeErrorKernel d K v xy‖^2 ∂((volume : Measure ℝ).prod volume)) ≤
        (101/100)*(8/a)*C^2*exponentialMoment a d v := by
  obtain ⟨hg,hg'⟩ := derivativeErrorKernel_sq_bound ha hd hC hexp K v hK hv hdecay
  refine ⟨hg,hg'.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (derivativeEdgeMass_integral_le (d:=d) v hv he)
    (by positivity : 0 ≤ (101/100 : ℝ)*(2/a))).trans_eq (by ring)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
