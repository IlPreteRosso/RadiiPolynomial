import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualWaveTerms
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ConstantShift
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TermBudget

noncomputable section
open MeasureTheory ContinuousLinearMap Complex Set
open scoped FourierTransform ENNReal

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem regularized_error_norm (d : ℝ) [hd : Fact (0 < d)]
    (K w : ℝ → ℂ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hE : Real.exp (-a*d) ≤ 1/1000)
    (hDK : ∀ t, ‖K t‖ ≤ C*Real.exp (-a*|t|)) (hK : Continuous K) (hKI : Integrable K)
    (hFourier : 𝓕 K = w)
    (hw : Measurable w) (W : ℝ) (hW₀ : 0 ≤ W) (hW : ∀ x, ‖w x‖ ≤ W)
    (v : ℝ → ℂ) (hv : Continuous v) (V : ℝ) (hV₀ : 0 ≤ V) (hV : ∀ x, ‖v x‖ ≤ V)
    (he : Function.Even fun x => ‖v x‖) {E : ℝ} (hE₀ : 0 ≤ E)
    (hB : (101/100)*(8/a)*C^2*exponentialMoment a d v ≤ E^2) (u : ComplexL2) :
    ‖windowMult d v hv.measurable V hV₀ hV
        (lineMultiplier w hw W hW₀ hW u-cellAt d w W hW₀ hW u)‖ ≤ E*‖u‖ := by
  let Q := windowMult d v hv.measurable V hV₀ hV
    (lineMultiplier w hw W hW₀ hW u-cellAt d w W hW₀ hW u)
  obtain ⟨hKp,hKb⟩ := derivativeKernel_moment_bound ha hd.out hC hE K v hK.measurable hv he hDK
  obtain ⟨hP,hPb⟩ := kernelAction_bound _ u hKp (Lp.memLp u)
  have heq := regularized_difference_ae d K w ha hC hDK hK hKI hFourier hw W hW₀ hW v hv V hV₀ hV u
  have hun : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
    change lpNorm u 2 volume ^ 2 = _
    rw [lpNorm_two _ (Lp.aestronglyMeasurable u),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hqn : ‖Q‖^2 = ∫ x, ‖kernelAction (derivativeErrorKernel d K v) u x‖^2 := by
    change lpNorm Q 2 volume ^ 2 = _
    rw [lpNorm_two _ (Lp.aestronglyMeasurable Q),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    change Q x = _ at hx
    rw [hx]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [hqn,mul_pow,hun]
  exact hPb.trans (mul_le_mul_of_nonneg_right (hKb.trans hB) (integral_nonneg fun _ => sq_nonneg _))

private theorem perturbation_bound (d : ℝ) [Fact (0 < d)]
    (w z : ℝ → ℂ) (hw : Measurable w) (hz : Measurable z)
    (W Z : ℝ) (hW₀ : 0 ≤ W) (hZ₀ : 0 ≤ Z) (hW : ∀ x, ‖w x‖ ≤ W) (hZ : ∀ x, ‖z x‖ ≤ Z)
    (v : ℝ → ℂ) (hv : Measurable v) (V : ℝ) (hV₀ : 0 ≤ V) (hV : ∀ x, ‖v x‖ ≤ V)
    {δ E : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ x, ‖w x-z x‖≤δ)
    (u : ComplexL2)
    (hE : ‖windowMult d v hv V hV₀ hV
        (lineMultiplier z hz Z hZ₀ hZ u-cellAt d z Z hZ₀ hZ u)‖ ≤ E*‖u‖) :
    ‖windowMult d v hv V hV₀ hV
        (lineMultiplier w hw W hW₀ hW u-cellAt d w W hW₀ hW u)‖ ≤
      (E+2*V*δ)*‖u‖ := by
  let G := windowMult d v hv V hV₀ hV
  let S := lineMultiplier w hw W hW₀ hW
  let T := lineMultiplier z hz Z hZ₀ hZ
  let A := cellAt d w W hW₀ hW u
  let B := cellAt d z Z hZ₀ hZ u
  have hG : ‖G‖ ≤ V := mulOperator_norm_le _ _ _ _ _
  have hST : ‖S-T‖ ≤ δ := lineMultiplier_diff_le _ _ _ _ _ _ _ _ _ _ hδ₀ hδ
  have hAB : ‖A-B‖ ≤ δ*‖u‖ := cellAt_diff_bound d _ _ _ _ _ _ _ _ hδ₀ hδ _
  have hL : ‖S u-T u‖ ≤ δ*‖u‖ :=
    ((S-T).le_opNorm _).trans (mul_le_mul_of_nonneg_right hST (norm_nonneg _))
  have hLoc (x y : ComplexL2) (h : ‖x-y‖≤δ*‖u‖) :
      ‖G (x-y)‖ ≤ V*(δ*‖u‖) :=
    (G.le_opNorm _).trans (mul_le_mul hG h (norm_nonneg _) hV₀)
  change ‖G (S u-A)‖ ≤ _
  rw [show S u-A=(T u-B)+(S u-T u)-(A-B) by abel, map_sub,map_add]
  calc
    _ ≤ (‖G (T u-B)‖+‖G (S u-T u)‖)+‖G (A-B)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ E*‖u‖+V*(δ*‖u‖)+V*(δ*‖u‖) := add_le_add (add_le_add hE (hLoc _ _ hL)) (hLoc _ _ hAB)
    _ = _ := by ring

namespace WaveTerms
variable {m : GraphModel} {p : WaveData} {a s : ℝ} (P : WaveTerms m p a s)

def cellTerm (k : CenterTerm) : ComplexL2 →L[ℂ] ComplexL2 :=
  letI : Fact (0 < (p.halfWidth:ℝ)) := ⟨Nat.cast_pos.2 P.width_pos⟩
  (P.profileMultiplier k).comp (cellAtCLM p.halfWidth (fullAngularTerm m k) 1201
    (by norm_num) (P.fullAngular_bound k))

def cellSum : ComplexL2 →L[ℂ] ComplexL2 := P.cellTerm .zero + P.cellTerm .first + P.cellTerm .second

theorem lineTerm_cellTerm_norm_le (k : CenterTerm)
    (hexp : Real.exp (-a*p.halfWidth)≤1/1000) {E : ℝ} (hE : 0≤E)
    (h : (101/100)*(8/a)*(P.family.kernelConstant k)^2*
      exponentialMoment a p.halfWidth (fun x => (actualTermProfile k p x:ℂ)) ≤ E^2) :
    ‖P.lineTerm k - P.cellTerm k‖ ≤
      E+2*(P.amplitudeBound k)*(if k=.zero then 0 else 1/800) := by
  let d : ℝ := p.halfWidth
  let : Fact (0 < d) := ⟨Nat.cast_pos.2 P.width_pos⟩
  let v := fun x => (actualTermProfile k p x:ℂ)
  have hv : Continuous v := Complex.continuous_ofReal.comp (actualTermProfile_continuous k p)
  let G := P.profileMultiplier k
  let w := angularTerm m k
  let z := angularSmoothed m k
  let δ : ℝ := if k=.zero then 0 else 1/800
  have hδ : 0 ≤ δ := by unfold δ; split_ifs <;> norm_num
  have hV₀ := P.amplitude_nonneg k
  have hV := P.amplitude k
  have hS := P.family.continuous_angularTerm k
  have hT := P.family.continuous_angularSmoothed k
  have hS' := P.family.norm_angularTerm k
  have hT' := P.family.norm_angularSmoothed k
  have hK := P.family.termKernel_properties k
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg hE (mul_nonneg (mul_nonneg (by norm_num) hV₀) hδ))
  intro u
  change ‖G (lineMultiplier (fullAngularTerm m k) (P.fullAngular_continuous k).measurable
      1201 (by norm_num) (P.fullAngular_bound k) u) -
    G (cellAt d (fullAngularTerm m k) 1201 (by norm_num) (P.fullAngular_bound k) u)‖ ≤ _
  rw [← map_sub]
  unfold G profileMultiplier
  have hShift := windowed_difference_sub_const d w (gravityLocal m k) hS.measurable 1200
    (by norm_num) hS' 1201 (by norm_num) (P.fullAngular_bound k) v hv.measurable
    (P.amplitudeBound k) hV₀ hV u
  refine (congrArg norm hShift).le.trans ?_

  apply perturbation_bound d w z hS.measurable hT.measurable 1200 1201
    (by norm_num) (by norm_num) hS' hT' v hv.measurable (P.amplitudeBound k) hV₀ hV hδ
    (P.family.error k) _
  exact regularized_error_norm d (termKernel m k) z P.family.height_pos (P.family.kernelConstant_nonneg k)
    hexp (P.family.decay k) hK.1 hK.2.1 hK.2.2 hT.measurable 1201 (by norm_num) hT'
    v hv (P.amplitudeBound k) hV₀ hV (actualTermProfile_norm_even k p) hE h u

end WaveTerms
end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
