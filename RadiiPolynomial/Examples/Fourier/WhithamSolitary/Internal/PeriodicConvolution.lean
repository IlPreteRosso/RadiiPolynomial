import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellFourierL2
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.SpatialTail
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.L1Periodization
import Mathlib.Analysis.Convolution

/-! The convolution on one period reads back to the sampled Fourier
multiplier. Haar measure is normalized on the circle. -/

noncomputable section
open MeasureTheory Set Complex Filter
open scoped ENNReal FourierTransform Convolution

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization

variable {T : ℝ} [hT : Fact (0 < T)]

private abbrev μT := @AddCircle.haarAddCircle T _

def circleConv (f g : AddCircle T → ℂ) : AddCircle T → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ, μT] g

theorem fourierCoeff_circleConv {f g : AddCircle T → ℂ}
    (hF : Integrable f μT) (hG : Integrable g μT) (k : ℤ) :
    AddCircle.fourierCoeff (circleConv f g) k =
      AddCircle.fourierCoeff f k*AddCircle.fourierCoeff g k := by
  let χ : C(AddCircle T,ℂ) := AddCircle.fourier (-k)
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hχ (x y : AddCircle T) : χ (x+y) = χ x*χ y := by
    simp only [χ, AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have hN (x : AddCircle T) : ‖χ x‖ = 1 := by simp [χ]
  let H := fun xy : AddCircle T × AddCircle T => χ xy.1 * (f xy.2*g (xy.1-xy.2))
  have hI := hF.convolution_integrand L hG
  have h0 : Integrable H (μT.prod μT) := hI.norm.mono'
    (χ.continuous.measurable.comp measurable_fst |>.aestronglyMeasurable.mul hI.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun xy => by
      unfold H
      rw [norm_mul,hN,one_mul]
      rfl)
  calc
    _ = ∫ x, ∫ y, H (x,y) ∂μT ∂μT := by
      unfold AddCircle.fourierCoeff circleConv H
      simp_rw [smul_eq_mul, convolution_def, ← integral_const_mul]
      rfl
    _ = ∫ y, ∫ x, H (x,y) ∂μT ∂μT := (integral_integral_swap h0)
    _ = ∫ y, (χ y*f y)*(∫ x, χ x*g x ∂μT) ∂μT := by
      apply integral_congr_ae
      filter_upwards with y
      have hE (x : AddCircle T) :
          H (x+y,y) = (χ y*f y)*(χ x*g x) := by
        unfold H
        simp only
        rw [hχ,add_sub_cancel_right]
        ring
      rw [← integral_add_right_eq_self (fun x => H (x,y)) y]
      simp_rw [hE,integral_const_mul]
    _ = _ := by rw [integral_mul_const]; rfl

variable (d : ℝ) [hd : Fact (0 < d)]

local instance : Fact (0 < 2*d) := ⟨by linarith [hd.out]⟩

omit hd in
theorem periodize_periodic (K : ℝ → ℂ) : Function.Periodic (periodize d K) (2*d) := by
  intro x
  unfold periodize
  have he (j : ℤ) : K (x+2*d+2*d*(j:ℝ)) = K (x+2*d*((Equiv.addRight (1:ℤ) j : ℤ):ℝ)) := by
    congr 1
    simp [Int.cast_add]
    ring
  simp_rw [he]
  exact (Equiv.addRight (1:ℤ)).tsum_eq (fun j : ℤ => K (x+2*d*(j:ℝ)))

def periodizedCircle (K : ℝ → ℂ) : AddCircle (2*d) → ℂ :=
  (periodize_periodic d K).lift

omit hd in
theorem periodizedCircle_coe (K : ℝ → ℂ) (x : ℝ) :
    periodizedCircle d K (x : AddCircle (2*d)) = periodize d K x :=
  Function.Periodic.lift_coe _ _

theorem periodizedCircle_lift (K : ℝ → ℂ) :
    periodizedCircle d K = AddCircle.liftIoc (2*d) (-d) (periodize d K) := by
  funext t
  let x := AddCircle.equivIoc (2*d) (-d) t
  rw [← AddCircle.coe_equivIoc (y:=t) (a:=-d),periodizedCircle_coe,
    AddCircle.liftIoc_coe_apply x.property]

theorem periodizedCircle_measurable (K : ℝ → ℂ) (hK : Measurable K) :
    Measurable (periodizedCircle d K) := by
  rw [periodizedCircle_lift]
  have hM : Measurable (periodize d K) :=
    Measurable.tsum fun j => hK.comp (by fun_prop)
  exact hM.comp (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (2*d) (-d)).measurable)

theorem periodizedCircle_has_bound {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (K : ℝ → ℂ) (hE : ∀ x : ℝ, ‖K x‖ ≤ C*Real.exp (-a*|x|)) :
    ∃ Q ≥ 0, ∀ t, ‖periodizedCircle d K t‖ ≤ Q := by
  let q := Real.exp (-a*(2*d))
  have hq : q < 1 := Real.exp_lt_one_iff.2 (by have h := mul_pos ha (show 0 < 2*d from by linarith [hd.out]); nlinarith)
  have h0 : 0 ≤ q := Real.exp_nonneg _
  have hS : Summable (fun j : ℤ => q^j.natAbs) := by
    have hG := (summable_geometric_of_lt_one h0 hq).mul_right q
    have hNat (n : ℕ) : ((n:ℤ)+1).natAbs = n+1 := by
      have he : (n:ℤ)+1 = ((n+1:ℕ):ℤ) := by norm_num
      exact (congrArg Int.natAbs he).trans (Int.natAbs_natCast _)
    apply Summable.of_add_one_of_neg_add_one
    · simpa only [hNat,pow_succ] using hG
    · simpa only [Int.natAbs_neg,hNat,pow_succ] using hG
  let Q := C*Real.exp (a*d)
  have hQ : 0 ≤ Q := mul_nonneg hC (Real.exp_nonneg _)
  have hS' := hS.mul_left Q
  refine ⟨∑' j : ℤ, Q*q^j.natAbs,tsum_nonneg (fun _ => by positivity),?_⟩
  intro t
  let y := AddCircle.equivIoc (2*d) (-d) t
  let x : ℝ := y
  have hx : |x| ≤ d := by
    apply abs_le.2
    have hy := y.property
    change -d < x ∧ x ≤ -d+2*d at hy
    constructor <;> linarith [hy.1,hy.2]
  rw [← AddCircle.coe_equivIoc (y:=t) (a:=-d),periodizedCircle_coe]
  have hb (j : ℤ) : ‖K (x+2*d*(j:ℝ))‖ ≤ Q*q^j.natAbs := by
    have tri := abs_sub_le (x+2*d*(j:ℝ)) x 0
    have tr : |2*d*(j:ℝ)| ≤ |x+2*d*(j:ℝ)|+|x| := by
      simpa only [sub_zero,add_sub_cancel_left] using abs_sub (x+2*d*(j:ℝ)) x
    have hj : |(j:ℝ)| = (j.natAbs:ℝ) := by
      have hh : ((j.natAbs:ℤ):ℝ) = |(j:ℝ)| := by rw [Int.natCast_natAbs,Int.cast_abs]
      simpa only [Int.cast_natCast] using hh.symm
    rw [abs_mul,abs_of_pos (by linarith [hd.out] : 0<2*d),hj] at tr
    have he : (-a)*|x+2*d*(j:ℝ)| ≤ a*d+(j.natAbs:ℝ)*(-a*(2*d)) := by nlinarith
    refine (hE _).trans ?_
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) hC
    rw [Real.exp_add,Real.exp_natCast_mul,← mul_assoc] at h
    exact h
  have hS'' := hS'.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hS'').trans (hS''.tsum_le_tsum hb hS')

theorem scaledPeriodized_fourier (K : ℝ → ℂ) (hK : Integrable K) (k : ℤ) :
    AddCircle.fourierCoeff (fun t => (2*(d:ℂ))*periodizedCircle d K t) k =
      (𝓕 K) ((k:ℝ)/(2*d)) := by
  rw [AddCircle.fourierCoeff_const_mul, periodizedCircle_lift,AddCircle.fourierCoeff_liftIoc_eq]
  have hper {r : ℝ} (hr : -d < r) (h : r = d) :
      AddCircle.fourierCoeffOn hr (periodize d K) k = periodCoeff hd.out (periodize d K) k := by
    subst r
    rfl
  rw [hper _ (by ring)]
  unfold periodize
  rw [periodCoeff_periodize_L1 hd.out hK]
  have hD : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.out.ne'
  push_cast
  field_simp

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
