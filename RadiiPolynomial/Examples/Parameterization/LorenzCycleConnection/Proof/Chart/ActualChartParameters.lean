import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.FrozenTrace

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleBridge

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DerivativeModes

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ReturnCoverageArithmetic

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.PhysicalCycles

/-! The actual checked center ball supplies both real scalar errors
needed by the chart numerics. -/
noncomputable section
set_option maxRecDepth 4096
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head Metric

private theorem scalar_ball_change (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ))
    (p : Slot) (hw : w p=1) :
    |(stateCoeff p x).re-(stateCoeff p (centerState o)).re|≤(rho o:ℝ) := by
  have h := lpOneAlg.norm_apply_le_norm (x-centerState o) p
  rw [lpOneAlg.norm_eq_abs_toReal_mul_weight,WeightedScalar.fiberTrivialization_weight,
    lpOneAlg.toRealSeq_sub,Pi.sub_apply,hw,mul_one] at h
  have hEq : (stateCoeff p x).re-(stateCoeff p (centerState o)).re =
      (stateCoeff p x-stateCoeff p (centerState o)).re := Complex.sub_re _ _ |>.symm
  rw [hEq]
  apply (Complex.abs_re_le_norm _).trans h |>.trans
  simpa only [mem_closedBall,dist_eq_norm,show correctionRadius o=rho o by cases o <;> rfl] using hx

theorem frequency_ball_change (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ)) :
    |omega x-(actualReferenceFrequency o:ℝ)|≤(rho o:ℝ) := by
  have h := scalar_ball_change o x hx .frequency rfl
  simpa only [actualReferenceFrequency,omega,center_frequency,Complex.div_natCast_re,
    Complex.intCast_re,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using h

def nominalRate (o : Label) : ℝ := (exponent (center o):ℝ)/(scale:ℝ)

theorem rate_ball_change (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ)) :
    |exponentReal x-nominalRate o|≤(rho o:ℝ) := by
  have h := scalar_ball_change o x hx .rate rfl
  simpa only [nominalRate,exponentReal,center_rate,Complex.div_natCast_re,
    Complex.intCast_re] using h

theorem absolute_rate_enclosure (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ)) :
    (absRateLo o:ℝ)≤|exponentReal x| ∧ |exponentReal x|≤(absRateHi o:ℝ) := by
  have h := rate_ball_change o x hx
  have hs : (0:ℝ)≤scale := by positivity
  have he : |nominalRate o|=((exponent (center o)).natAbs:ℝ)/(scale:ℝ) := by
    rw [nominalRate,abs_div,abs_of_nonneg hs,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  have h₁ := abs_sub_abs_le_abs_sub (nominalRate o) (exponentReal x)
  rw [abs_sub_comm (nominalRate o)] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (exponentReal x) (nominalRate o)
  rw [he] at h₁ h₂
  push_cast [absRateLo,absRateHi]
  exact ⟨by linarith [h₁.trans h],by linarith [h₂.trans h]⟩

theorem period_positive (o : Label) : 0<RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.periodQ (boundary o) := by
  cases o <;> norm_num [RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.periodQ,boundary]

theorem reference_frequency_interval (o : Label) :
    (oldFrequencyLow o:ℝ)≤referenceOmega (boundary o) ∧
      referenceOmega (boundary o)≤(oldFrequencyHigh o:ℝ) := by
  have hp : 0<(RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.periodQ (boundary o):ℝ) := by exact_mod_cast period_positive o
  have h := RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.piBox_contains
  simp only [oldFrequencyLow,oldFrequencyHigh,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,referenceOmega]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 (by norm_num)) hp.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by norm_num)) hp.le⟩

theorem real_frequency_gap (o : Label) (x : State)
    (hx : x∈closedBall (centerState o) (correctionRadius o:ℝ)) :
    |omega x-referenceOmega (boundary o)|≤(frequencyGap o:ℝ) := by
  let A := (actualReferenceFrequency o:ℝ)
  let R := referenceOmega (boundary o)
  let lo := (oldFrequencyLow o:ℝ)
  let hi := (oldFrequencyHigh o:ℝ)
  have hI := reference_frequency_interval o
  have hmax : |A-R|≤max |A-lo| |A-hi| := by
    apply abs_le.mpr
    refine ⟨?_,?_⟩
    · have h := (neg_le_neg (le_max_right |A-lo| |A-hi|)).trans (neg_abs_le (A-hi))
      change -max |A-lo| |A-hi|≤A-R
      linarith [hI.2]
    · have h := (le_abs_self (A-lo)).trans (le_max_left |A-lo| |A-hi|)
      change A-R≤max |A-lo| |A-hi|
      linarith [hI.1]
  rw [show omega x-R=(omega x-A)+(A-R) by ring]
  have hω := frequency_ball_change o x hx
  have ht := (abs_add_le (omega x-A) (A-R)).trans (add_le_add hω hmax)
  simpa only [frequencyGap,Rat.cast_add,Rat.cast_max,Rat.cast_abs,Rat.cast_sub,A,R,lo,hi] using ht

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
