import RadiiPolynomial.Examples.Marchal.Proof.Center.FamilyActions

/-! Parameter mode translations commute with the time operators.
This permits a test on the unit parameter atom for each time column. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def parameterShift (n : ℤ) : Family →L[ℂ] Family :=
  mulLeftCLM (single (0,n) (1:ℂ))

theorem parameterShift_apply (f : Family) (n : ℤ) :
    parameterShift n f=(single (0,n) (1:ℂ))*f := rfl

theorem norm_parameterShift_le (n : ℤ) : ‖parameterShift n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [parameterShift_apply]
  have h : ‖(single (0,n) (1:ℂ) : Family)‖=1 := by
    rw [norm_single,WeightedScalar.fiberTrivialization_weight,norm_one,one_mul]
    change (11/10:ℝ)^0 * 1=1
    norm_num
  simpa only [h] using norm_mul_le (single (0,n) (1:ℂ) : Family) f

theorem parameterShift_coeff (f : Family) (n : ℤ) (p : ℤ×ℤ) :
    toRealSeq (parameterShift n f) p=toRealSeq f (p.1,p.2-n) := by
  rw [parameterShift_apply,mul_comm,toRealSeq_mul_single]
  rw [mul_one]
  rcases p with ⟨k,l⟩
  change toRealSeq f (k-0,l-n)=toRealSeq f (k,l-n)
  rw [sub_zero]

theorem parameterShift_commute_diag (s : ℤ → ℂ) (C : ℝ) (hC : ∀ k, ‖s k‖≤C)
    (f : Family) (n : ℤ) :
    diagCLM (fun p => s p.1) C (fun p => hC p.1) (parameterShift n f) =
      parameterShift n (diagCLM (fun p => s p.1) C (fun p => hC p.1) f) := by
  apply ext_toRealSeq
  funext p
  rw [toRealSeq_diagCLM,parameterShift_coeff,parameterShift_coeff,toRealSeq_diagCLM]

theorem parameterShift_commute_reflect (f : Family) (n : ℤ) :
    timeReflect (parameterShift n f)=parameterShift n (timeReflect f) := by
  rw [parameterShift_apply,map_mul,parameterShift_apply]
  congr 1
  rw [timeReflect,autMap_single]
  rfl

theorem parameterShift_commute_zero (f : Family) (n : ℤ) :
    atTimeZero (parameterShift n f)=parameterShift n (atTimeZero f) := by
  rw [parameterShift_apply,atTimeZero,parameterShift_apply,map_mul,map_mul,
    timeZero_single,embSnd_single]
  rfl

theorem parameterShift_commute_multiplier (a f : Family) (n : ℤ) :
    a * parameterShift n f=parameterShift n (a*f) := by
  rw [parameterShift_apply,parameterShift_apply]
  ring

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
