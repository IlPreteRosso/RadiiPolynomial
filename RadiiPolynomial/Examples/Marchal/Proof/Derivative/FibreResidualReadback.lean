import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreRestriction
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.FibreStepNatural
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.LiftedTrajectory

/-! The actual ten-row residual at a fixed parameter, with bounded
linear time differentiation on the verified finite head. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry RadiiPolynomial.Examples.Marchal.Internal.Residual
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open scoped BigOperators Matrix

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩
def fibreShift (s : ℝ) : FourierL1 sourceWeight→L[ℂ]FourierL1 sourceWeight :=
  diagCLM (phase s) 1 fun k => (phase_norm s k).le

def fibreMean : FourierL1 sourceWeight→L[ℂ]FourierL1 sourceWeight :=
  diagCLM (fun k => if k=0 then 1 else 0) 1 (by intro k; split_ifs <;> simp)

def fibreFiniteDeriv : FourierL1 sourceWeight→L[ℂ]FourierL1 sourceWeight :=
  diagCLM derivSymbol 70 derivSymbol_le

def fibreDelta (s : ℝ) (f : FourierL1 sourceWeight) : FourierL1 sourceWeight :=
  f-fibreShift (s*angle) f

def fibreLowerOrder (θ : ℝ) (f : Fibre) : Fin 10→ FourierL1 sourceWeight :=
  let ω : FourierL1 sourceWeight := (((1-Real.cos θ)/2:ℝ):ℂ) • (1:FourierL1 sourceWeight)
  let a := f 0
  let w3 := (f 9)^3
  let d := fibreDelta 1
  let gravity (i : Fin 10) := w3*d (f i)+fibreReflect w3*fibreDelta 2 (f i)
  ![fibreAtTimeZero (f 5)-1,
    fibreMean (f 3),
    fibreAtTimeZero ((f 9)^2*((d (f 3))^2+(d (f 4))^2+a*(d (f 5))^2))-1,
    f 1-ω^2*f 3+2*ω*f 7+gravity 3,
    -(ω^2*f 4)-2*ω*f 6+gravity 4,
    gravity 5,-f 6,-f 7,-f 8,
    f 2+w3*(d (f 3)*d (f 6)+d (f 4)*d (f 7)+a*d (f 5)*d (f 8))]

def fibreBoundedRaw (θ : ℝ) (f : Fibre) : Fin 10→ FourierL1 sourceWeight :=
  let d := fibreFiniteDeriv
  fun j => (![0,0,0,d (f 6),d (f 7),d (f 8),d (f 3),d (f 4),d (f 5),d (f 9)] :
    Fin 10→ FourierL1 sourceWeight) j+fibreLowerOrder θ f j

theorem partialEval_omega_value (θ : ℝ) :
    partialEval θ RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega=
      (((1-Real.cos θ)/2:ℝ):ℂ) • (1:FourierL1 sourceWeight) := by
  unfold RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual.omega
  have h1 : partialEval θ (1:Family)=(1:FourierL1 sourceWeight) := by
    rw [←partialEvalAlg_readback]
    exact map_one (partialEvalAlg θ)
  rw [map_sub,map_smul,h1,map_smul,map_add,partialEval_atom,partialEval_atom]
  rw [one_eq_single_zero]
  apply ext_toRealSeq
  funext k
  have hP : phase θ 1+phase θ (-1)=2*(Real.cos θ:ℂ) := by
    rw [Complex.ofReal_cos]
    unfold phase Complex.cos
    norm_num
    ring
  simp only [toRealSeq_sub,toRealSeq_smul,toRealSeq_add,toRealSeq_single,
    Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  split_ifs <;> simp_all
  all_goals ring

theorem partialEval_boundedRaw (θ : ℝ) (x : Ambient) (j : Fin 10) :
    partialEval θ (boundedRaw x j)=fibreBoundedRaw θ (fibrePoint θ x) j := by
  have hMul (a b : Family) :
      partialEval θ (a*b)=partialEval θ a*partialEval θ b := by
    rw [←partialEvalAlg_readback]
    exact map_mul (partialEvalAlg θ) _ _
  have hPow (a : Family) (n : ℕ) : partialEval θ (a^n)=partialEval θ a^n := by
    rw [←partialEvalAlg_readback]
    exact map_pow (partialEvalAlg θ) _ _
  have hOne : partialEval θ (1:Family)=(1:FourierL1 sourceWeight) := by
    rw [←partialEvalAlg_readback]
    exact map_one (partialEvalAlg θ)
  have hTwo : partialEval θ (2:Family)=(2:FourierL1 sourceWeight) := by
    rw [←partialEvalAlg_readback]
    exact map_ofNat (partialEvalAlg θ) 2
  have hD (f : Family) : partialEval θ (finiteDeriv f)=fibreFiniteDeriv (partialEval θ f) :=
    partialEval_retainedDiag θ _ _ _ _
  have hMean (f : Family) : partialEval θ (timeMean f)=fibreMean (partialEval θ f) := by
    unfold timeMean fibreMean
    exact partialEval_retainedDiag θ f (fun k => if k=0 then 1 else 0) 1
      (by intro k; split_ifs <;> simp)
  have hDelta (s : ℝ) (f : Family) : partialEval θ (delta s f)=fibreDelta s (partialEval θ f) := by
    unfold delta fibreDelta timeShift fibreShift
    rw [map_sub,partialEval_retainedDiag θ f (phase (s*angle)) 1
      (fun k => (phase_norm _ k).le)]
  change partialEval θ (truncateDerivative x j+lowerWords exactDelta x j)=_
  rw [exactLowerWords]
  fin_cases j <;> simp [truncateDerivative,lowerOrder,fibreBoundedRaw,fibreLowerOrder,
    map_add,map_sub,map_neg,hMul,hPow,hOne,hTwo,hD,hMean,hDelta,
    partialEval_timeReflect,partialEval_atTimeZero,partialEval_omega_value,fibrePoint]

theorem slice_step_zero_of_bound_raw (θ : ℝ) (x : ClosedState)
    (hRaw : ∀ j, fibreBoundedRaw θ (fibrePoint θ x.val) j=0)
    (hHigh : ∀ j, partialEval θ (highInput x.val j)=0) :
    fibrePoint θ (validatedStep x).val=0 := by
  have he (j : Fin 10) : partialEval θ (boundedRaw x.val j)=partialEval θ ((0:Ambient) j) := by
    rw [partialEval_boundedRaw,hRaw]
    simp
  ext j
  change partialEval θ (highInput x.val j+sourceReturn (boundedRaw x.val) j)=0
  rw [map_add,hHigh,sourceReturn_fibre_congr θ _ _ he j,map_zero,zero_add]
  simp

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
