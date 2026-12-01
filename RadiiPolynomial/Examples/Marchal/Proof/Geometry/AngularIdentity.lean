import RadiiPolynomial.Examples.Marchal.Proof.Geometry.DividedReadback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.EndpointFibreShape
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TrajectoryUnfolding
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Validation RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier RadiiPolynomial.Examples.Marchal
open Polynomial Polynomial.Chebyshev
noncomputable section
local instance : Fact (1≤(sourceWeight:ℝ)) := ⟨by change (1:ℝ)≤11/10;norm_num⟩

def timeLane (x:ClosedState) (j:Fin 10) := partialEval 0 (x.val j)
theorem lane_time (x:ClosedState) (j:Fin 10) (t:ℝ) :
    scalarTimeEval t (timeLane x j)=trajectory (fun i=>x.val i) 0 j t := by
  change scalarTimeEval t (partialEval 0 (x.val j))=scalarRealization 0 t (x.val j)
  rw [scalarTimeEval_readback,scalarRealization_readback]

theorem zero_forbidden (x:ClosedState) (j:Fin 10) (k:ℤ) (hk:¬allowedMode j k) :
    toRealSeq (timeLane x j) k=0 := by
  have hM:=((mem_iff_marks _).mp x.property).2.2 j
  have h:selectTime k (x.val j)=0 := by
    apply ext_toRealSeq;funext n
    rw [selectTime_coeff,toRealSeq_zero,Pi.zero_apply]
    exact hM k n hk
  rw [timeLane,partialEval_coefficient,h,map_zero]

theorem quarter_odd (x:ClosedState) (j:Fin 10) (hj:j=4 ∨ j=5) (t:ℝ) :
    scalarTimeEval (Real.pi-t) (timeLane x j)= -scalarTimeEval t (timeLane x j) := by
  have ht := trajectory_reflection x 0 j (by rcases hj with rfl|rfl <;> decide) t
  rw [←lane_time,←lane_time] at ht
  let sign:ℂ:=if j=4 then 1 else -1
  have hp : scalarTimeEval (Real.pi-t) (timeLane x j)=sign*scalarTimeEval (-t) (timeLane x j) := by
    rw [scalarTimeEval_readback,scalarTimeEval_readback]
    unfold realization
    rw [←tsum_mul_left]
    apply tsum_congr;intro k
    change toRealSeq (timeLane x j) k*phase (Real.pi-t) k=sign*(toRealSeq (timeLane x j) k*phase (-t) k)
    rw [show Real.pi-t=Real.pi+(-t) by ring,phase_additive_time,phase_pi_sign]
    by_cases h:allowedMode j k
    · rcases hj with rfl|rfl <;> simp [allowedMode] at h <;>
        simp [sign,h]
    · rw [zero_forbidden _ _ _ h];ring
  rw [hp,ht]
  rcases hj with rfl|rfl <;> norm_num [sign,reflectionSign]

def dividedRe (f:FourierL1 sourceWeight) (s:ℝ) := (dividedValue f s).re
def slopeRe (f:FourierL1 sourceWeight) (s:ℝ) (hs:|s|≤1) := (dividedSlope s hs f).re

theorem read_divided (x:ClosedState) (j:Fin 10) (hj:j=4 ∨ j=5) (t:ℝ) :
    readReal x 0 j t=Real.cos t*dividedRe (timeLane x j) (Real.sin t) := by
  have h:=divided_read (timeLane x j) t
  rw [quarter_odd _ _ hj,sub_neg_eq_add,add_self_div_two] at h
  unfold dividedRe
  rw [dividedValue_read _ _ (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)]
  have h':=congrArg Complex.re h.symm
  rw [lane_time] at h'
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h'

theorem read_kinematic_divided (x:ClosedState)
    (hRaw:∀ j p,rawResidual (fun i=>x.val i) j p=0) (j:Fin 3) (hj:j=1 ∨ j=2)
    (t:ℝ) (hs:Real.sin t∈Set.Ioo (-1:ℝ) 1) :
    let f:=timeLane x ⟨j.val+3,by omega⟩
    readV x 0 j t= -Real.sin t*dividedRe f (Real.sin t)+(Real.cos t)^2*slopeRe f (Real.sin t)
      (abs_le.mpr ⟨hs.1.le,hs.2.le⟩) := by
  let l:Fin 10:=⟨j.val+3,by omega⟩
  have hl:l=4 ∨ l=5 := by rcases hj with rfl|rfl <;> decide
  let f:=timeLane x l
  have hD:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Real.sin t) (dividedValue_hasDerivAt f _ hs)
  have he:readU x 0 j=fun t=>Real.cos t*dividedRe f (Real.sin t) :=
    funext fun t=>read_divided _ _ hl _
  have h:=readReal_kinematics x hRaw 0 j t
  rw [he] at h
  have d : HasDerivAt (dividedRe f) (slopeRe f (Real.sin t) _) (Real.sin t) := hD
  have e:=h.unique ((Real.hasDerivAt_cos t).mul (d.comp t (Real.hasDerivAt_sin t)))
  dsimp only
  change readV x 0 j t= -Real.sin t*dividedRe f (Real.sin t)+_ * slopeRe f (Real.sin t) _
  rw [e];ring

theorem angular_divided_identity (x:ClosedState)
    (hRaw:∀ j p,rawResidual (fun i=>x.val i) j p=0) (t:ℝ)
    (hs:Real.sin t∈Set.Ioo (-1:ℝ) 1) :
    let s:=Real.sin t
    let H:|s|≤1:=abs_le.mpr ⟨hs.1.le,hs.2.le⟩
    readU x 0 1 t*readV x 0 2 t-readU x 0 2 t*readV x 0 1 t =
      (Real.cos t)^3*(dividedRe (timeLane x 4) s*slopeRe (timeLane x 5) s H -
      dividedRe (timeLane x 5) s*slopeRe (timeLane x 4) s H) := by
  dsimp only
  rw [read_kinematic_divided x hRaw 1 (Or.inl rfl) t hs,read_kinematic_divided x hRaw 2 (Or.inr rfl) t hs]
  change readReal x 0 4 t*_ -readReal x 0 5 t*_=_
  rw [read_divided x 4 (Or.inl rfl),read_divided x 5 (Or.inr rfl)]
  simp only [show (⟨(1:Fin 3).val+3,by decide⟩:Fin 10)=4 by decide,
    show (⟨(2:Fin 3).val+3,by decide⟩:Fin 10)=5 by decide]
  ring
end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
