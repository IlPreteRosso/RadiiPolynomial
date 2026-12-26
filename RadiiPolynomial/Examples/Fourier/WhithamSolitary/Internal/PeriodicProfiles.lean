import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualWaveTerms
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellFourierL2

noncomputable section
open MeasureTheory Set Complex ContinuousLinearMap
open scoped ENNReal FourierTransform

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

variable {T : ℝ} [Fact (0 < T)]

theorem fourierCoeff_character_mul (n k : ℤ) (f : AddCircle T → ℂ) :
    AddCircle.fourierCoeff (fun x => AddCircle.fourier n x*f x) k = AddCircle.fourierCoeff f (k-n) := by
  unfold AddCircle.fourierCoeff
  simp only [smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [← mul_assoc,← AddCircle.fourier_add,show -k+n = -(k-n) by omega]

theorem finite_modes_fourierCoeff {ι : Type*} (s : Finset ι) (a : ι → ℂ) (n : ι → ℤ)
    {f : AddCircle T → ℂ} (hF : Integrable f AddCircle.haarAddCircle) (k : ℤ) :
    AddCircle.fourierCoeff (fun x => (∑ i ∈ s, a i*AddCircle.fourier (n i) x)*f x) k =
      ∑ i ∈ s, a i*AddCircle.fourierCoeff f (k-n i) := by
  simp_rw [Finset.sum_mul]
  have hI (i : ι) : Integrable (fun x => a i*AddCircle.fourier (n i) x*f x) AddCircle.haarAddCircle := by
    apply hF.bdd_mul (c:=‖a i‖)
      (((AddCircle.fourier (n i)).continuous.const_mul (a i)).aestronglyMeasurable)
    filter_upwards with x
    simp
  rw [show (fun x => ∑ i∈s, a i*AddCircle.fourier (n i) x*f x) =
    ∑ i∈s, fun x => a i*AddCircle.fourier (n i) x*f x from by funext x; simp only [Finset.sum_apply]]
  have hE := congrFun (AddCircle.fourierCoeff_sum s (fun i x => a i*AddCircle.fourier (n i) x*f x) (fun i _ => hI i)) k
  rw [hE,Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (fun x => a i*AddCircle.fourier (n i) x*f x) = fun x => a i*(AddCircle.fourier (n i) x*f x) by
    funext x; ring, AddCircle.fourierCoeff_const_mul, fourierCoeff_character_mul]

omit [Fact (0 < T)] in
theorem cellFourierCharacter (d : ℝ) (hd : 0 < d) (n : ℤ) (x : ℝ) :
    AddCircle.fourier n (x : AddCircle (2*d)) = Complex.exp (((cellFrequency d n*x:ℝ):ℂ)*Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  unfold cellFrequency
  push_cast
  have h : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  field_simp

def centreHalfMode (p : WaveData) (n : Fin (p.order+1)) : ℂ :=
  ((WaveData.cosineMultiplicity n.val : ℝ)*(p.projected n:ℝ)/2 : ℝ)

def profileModeFactor (m : GraphModel) (d : ℝ) (k : CenterTerm) (r : ℤ) : ℂ :=
  match k with
  | .zero => 2*m.lift*(cellFrequency d r:ℂ)^2
  | .first => -4*m.lift*Complex.I*(cellFrequency d r:ℂ)
  | .second => 2

def circleProfile (m : GraphModel) (p : WaveData) (k : CenterTerm)
    (x : AddCircle (2*(p.halfWidth : ℝ))) : ℂ :=
  ∑ n : Fin (p.order+1), centreHalfMode p n *
    (profileModeFactor m p.halfWidth k n.val * AddCircle.fourier n.val x +
      profileModeFactor m p.halfWidth k (-(n.val:ℤ)) * AddCircle.fourier (-(n.val:ℤ)) x)

theorem circleProfile_continuous (m : GraphModel) (p : WaveData) (k : CenterTerm) :
    Continuous (circleProfile m p k) := by
  unfold circleProfile
  fun_prop

theorem circleProfile_coe (m : GraphModel) (p : WaveData) (hd : 0 < p.halfWidth)
    (k : CenterTerm) (x : ℝ) :
    circleProfile m p k (x : AddCircle (2*(p.halfWidth:ℝ))) = (derivativeProfile m p k x:ℂ) := by
  have hd' : (0:ℝ) < p.halfWidth := Nat.cast_pos.2 hd
  have hμ (i : ℕ) : (WaveData.cosineMultiplicity i : ℝ) = if i=0 then 1 else 2 := by
    by_cases h : i=0 <;> norm_num [WaveData.cosineMultiplicity,h]
  have h₀ (r : ℤ) :
      cellFrequency p.halfWidth (-r) = -cellFrequency p.halfWidth r := by simp [cellFrequency,neg_div]
  have hF (i : ℕ) : (cellFrequency p.halfWidth (i:ℤ):ℝ) = (i:ℝ)*Real.pi/p.halfWidth := by simp [cellFrequency]
  have hcos (i : ℕ) :
      AddCircle.fourier (i:ℤ) (x : AddCircle (2*(p.halfWidth:ℝ))) + AddCircle.fourier (-(i:ℤ)) (x : AddCircle (2*(p.halfWidth:ℝ))) =
        2*(Real.cos (cellFrequency p.halfWidth (i:ℤ)*x):ℂ) := by
    rw [cellFourierCharacter p.halfWidth hd',cellFourierCharacter p.halfWidth hd',h₀,neg_mul,
      Complex.ofReal_neg,Complex.ofReal_cos,Complex.two_cos]
  have hsin (i : ℕ) :
      (AddCircle.fourier (-(i:ℤ)) (x : AddCircle (2*(p.halfWidth:ℝ))) - AddCircle.fourier (i:ℤ) (x : AddCircle (2*(p.halfWidth:ℝ)))) * Complex.I =
        2*(Real.sin (cellFrequency p.halfWidth (i:ℤ)*x):ℂ) := by
    rw [cellFourierCharacter p.halfWidth hd',cellFourierCharacter p.halfWidth hd',h₀,neg_mul,
      Complex.ofReal_neg,Complex.ofReal_sin,Complex.two_sin]
  cases k
  · simp only [circleProfile,derivativeProfile,centerSecond,cosineTable,Finset.mul_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := hcos i.val
    change _ = _
    simp only [profileModeFactor,h₀,Complex.ofReal_neg,neg_sq,← mul_add,h,centreHalfMode,hμ,derivTwoRows,hF]
    push_cast
    split_ifs <;> ring
  · simp only [circleProfile,derivativeProfile,centerSlope,cosineSlope,Finset.mul_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show centreHalfMode p i *
        (profileModeFactor m p.halfWidth .first i.val * AddCircle.fourier i.val (x : AddCircle (2*(p.halfWidth:ℝ))) +
          profileModeFactor m p.halfWidth .first (-(i.val:ℤ)) * AddCircle.fourier (-(i.val:ℤ)) (x : AddCircle (2*(p.halfWidth:ℝ)))) =
      centreHalfMode p i * (4*m.lift*(cellFrequency p.halfWidth i.val:ℂ)) *
        ((AddCircle.fourier (-(i.val:ℤ)) (x : AddCircle (2*(p.halfWidth:ℝ))) - AddCircle.fourier i.val (x : AddCircle (2*(p.halfWidth:ℝ))))*Complex.I) from by
      simp only [profileModeFactor,h₀,Complex.ofReal_neg]
      ring,hsin]
    simp only [centreHalfMode,hF,hμ]
    push_cast
    split_ifs <;> ring
  · simp only [circleProfile,derivativeProfile,interiorCenter,cosineTable,Finset.mul_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [profileModeFactor,← mul_add,hcos,centreHalfMode,hF,hμ]
    push_cast
    split_ifs <;> ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
