import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.TraceControlBridge

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.StageLift

/-! Signed Fourier synthesis of the finite trace used by the exact
archived shooting equations. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart

open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open RadiiPolynomial.Parameterization.HomologicalInverse
open RadiiPolynomial.Fourier
open scoped ComplexConjugate

def referenceOmega (s : Boundary) : ℝ := 2*Real.pi/(periodQ s:ℝ)

def referenceAmplitude (s : Boundary) (k : Mode) (j : Fin 3) : ℂ :=
  ((realAmplitude s k j:ℚ):ℂ)+Complex.I*((imagAmplitude s k j:ℚ):ℂ)

def referenceTerm (s : Boundary) (j : Fin 3) (k : Mode) : Layer chartNu :=
  if k.val=0 then single 0 (((realAmplitude s k j:ℚ):ℂ))
  else
    single (k.val:ℤ) (referenceAmplitude s k j) +
    single (-(k.val:ℤ)) (conj (referenceAmplitude s k j))

def referenceLayer (s : Boundary) (j : Fin 3) : Layer chartNu :=
  ∑ k : Mode, referenceTerm s j k

def referenceCoeff (s : Boundary) (j : Fin 3) : ℤ→ℂ :=
  toRealSeq (referenceLayer s j)

private theorem mode_frequency (s : Boundary) (k : Mode) (t : ℝ) :
    (k.val:ℝ)*(referenceOmega s*t)=frequency s k*t := by
  simp only [referenceOmega,frequency,scaleQ,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  ring

private theorem term_trace (s : Boundary) (i : Fin 3) (k : Mode) (t : ℝ) :
    ((circleLift chartNu (referenceTerm s i k)) ((referenceOmega s*t:ℝ):AddCircle (2*Real.pi))).re=
    (countMode k:ℝ)*((realAmplitude s k i:ℝ)*Real.cos (frequency s k*t)-
      (imagAmplitude s k i:ℝ)*Real.sin (frequency s k*t)) := by
  rw [referenceTerm]
  by_cases hk : k.val=0
  · rw [ite_eq_left hk,circleLift_apply_coe]
    simp [toRealSeq_single_eq_piSingle,realization_single,countMode,hk,frequency,scaleQ]
  · rw [ite_eq_right hk,map_add,ContinuousMap.add_apply,Complex.add_re,circleLift_apply_coe,circleLift_apply_coe]
    simp only [toRealSeq_single_eq_piSingle,realization_single,Int.cast_natCast,Int.cast_neg]
    have hangle :
      ((k.val:ℂ)*(referenceOmega s*t:ℝ)*Complex.I)=
        ((frequency s k*t:ℝ):ℂ)*Complex.I := by
      rw [←mode_frequency]
      push_cast
      rfl
    rw [show (-(k.val:ℂ))*(referenceOmega s*t:ℝ)*Complex.I =
      -(((k.val:ℂ))*(referenceOmega s*t:ℝ)*Complex.I) by ring,hangle]
    rw [show -(((frequency s k*t:ℝ):ℂ)*Complex.I) =
      ((-(frequency s k*t):ℝ):ℂ)*Complex.I by push_cast;ring]
    simp only [referenceAmplitude,Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.mul_im,countMode,ite_eq_right hk,Rat.cast_ofNat,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,
      ←Complex.ofReal_ratCast]

    ring

theorem frozen_trace_exact (s : Boundary) (i : Fin 3) (t : ℝ) :
    trace (referenceCoeff s i) (referenceOmega s) t=finiteTrace s t i := by
  change (realization (toRealSeq (referenceLayer s i)) (referenceOmega s*t)).re=_
  rw [←circleLift_apply_coe,referenceLayer,map_sum,ContinuousMap.sum_apply]
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun k _=>term_trace s i k t)

theorem frozen_ref_support (s : Boundary) (i : Fin 3) (k : ℤ) (hk : 70<k.natAbs) :
    referenceCoeff s i k=0 := by
  unfold referenceCoeff referenceLayer
  rw [toRealSeq_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hj := j.isLt
  have hn : k≠0 := by omega
  have hp : k≠(j.val:ℤ) := by omega
  have hm : k≠-(j.val:ℤ) := by omega
  unfold referenceTerm
  by_cases h : j.val=0
  · simp [h,toRealSeq_single,hn]
  · simp [h,toRealSeq_single,toRealSeq_add,Pi.add_apply,hp,hm]

theorem frozen_moments_summable (s : Boundary) (i : Fin 3) :
    Summable (fun k => ‖referenceCoeff s i k‖) ∧
    Summable (fun k => ‖derivCoeff (referenceCoeff s i) k‖) ∧
    Summable (fun k => ‖derivCoeff (derivCoeff (referenceCoeff s i)) k‖) := by
  constructor
  · apply summable_of_ne_finset_zero (s:=Finset.Icc (-70:ℤ) 70)
    intro k hk
    simp [frozen_ref_support s i k (by simp only [Finset.mem_Icc] at hk;omega)]
  constructor
  · apply summable_of_ne_finset_zero (s:=Finset.Icc (-70:ℤ) 70)
    intro k hk
    simp [derivCoeff,frozen_ref_support s i k (by simp only [Finset.mem_Icc] at hk;omega)]
  · apply summable_of_ne_finset_zero (s:=Finset.Icc (-70:ℤ) 70)
    intro k hk
    simp [derivCoeff,frozen_ref_support s i k (by simp only [Finset.mem_Icc] at hk;omega)]

theorem frozen_traceprime_exact (s : Boundary) (i : Fin 3) (t : ℝ) :
    traceDeriv (referenceCoeff s i) (referenceOmega s) t=finiteTracePrime s t i := by
  have hc := trace_hasDerivAt (frozen_moments_summable s i).2.1 (referenceOmega s) t
  have h := (hasDerivAt_pi.mp (finiteTrace_deriv s t)) i
  rw [funext (frozen_trace_exact s i)] at hc
  exact hc.unique h

theorem frozen_schedule (s : Boundary) (t : ℝ) (ht : (phaseBox s true).Contains t) :
    |t|≤1 := by
  apply abs_le.mpr
  have hA : ∀ b : Boundary, -1 ≤ (phaseBox b true).lo ∧ (phaseBox b true).hi ≤ 1 := by native_decide
  specialize hA s
  exact ⟨(by exact_mod_cast hA.1 : (-1:ℝ)≤(phaseBox s true).lo).trans ht.1,
    ht.2.trans (by exact_mod_cast hA.2 : ((phaseBox s true).hi:ℝ)≤1)⟩

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart
