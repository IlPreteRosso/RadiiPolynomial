import RadiiPolynomial.Examples.Marchal.Proof.Derivative.GroupIntegerAction
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.ParameterShift
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.TailAtoms

/-! The unnormalized signed time directions used by the compact columns. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

local instance : Fact (1 ≤ (RadiiPolynomial.Examples.Marchal.sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def timeDirection (j : Fin 10) (k n : ℤ) : Family :=
  ((directionAtoms j k).map fun (m,a) => single (m,n) (gaussianValue a)).sum

def columnDirection (j : Fin 10) (k n : ℤ) : Ambient :=
  injectL j (timeDirection j k n)

theorem shift_timeAtom (m n k : ℤ) (c : ℂ) :
    parameterShift m (single (k,n) c)=single (k,n+m) c := by
  rw [parameterShift_apply,single_mul_single,one_mul]
  congr 1
  simp [add_comm]

theorem shift_direction (j : Fin 10) (k n m : ℤ) :
    parameterShift m (timeDirection j k n)=timeDirection j k (n+m) := by
  unfold timeDirection
  rw [map_list_sum,List.map_map]
  simp [Function.comp_def,shift_timeAtom]

private theorem unit_atom_norm (k n : ℤ) (a : ℤ×ℤ) (h : ‖gaussianValue a‖=1) :
    ‖(single (k,n) (gaussianValue a):Family)‖=timeWeight k := by
  rw [norm_single,h,one_mul,WeightedScalar.fiberTrivialization_weight]
  change timeWeight k*1=_
  rw [mul_one]

theorem timeDirection_norm (j : Fin 10) (k n : ℤ) :
    ‖timeDirection j k n‖≤((directionAtoms j k).length:ℝ)*timeWeight k := by
  unfold timeDirection directionAtoms
  split_ifs
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.length_cons,
      List.length_nil,Nat.cast_succ,Nat.cast_zero]
    have h₁ : ‖gaussianValue (0,-1)‖=1 := by simp [gaussianValue,gauss]
    have h₂ : ‖gaussianValue (0,1)‖=1 := by simp [gaussianValue,gauss]
    refine (norm_add_le _ _).trans ?_
    rw [unit_atom_norm _ _ _ h₁,unit_atom_norm _ _ _ h₂,show timeWeight (-k)=timeWeight k by simp [timeWeight]]
    apply le_of_eq
    ring
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.length_cons,
      List.length_nil,Nat.cast_succ,Nat.cast_zero]
    have h₁ : ‖gaussianValue (1,0)‖=1 := by simp [gaussianValue,gauss]
    refine (norm_add_le _ _).trans ?_
    rw [unit_atom_norm _ _ _ h₁,unit_atom_norm _ _ _ h₁,show timeWeight (-k)=timeWeight k by simp [timeWeight]]
    apply le_of_eq
    ring
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.length_cons,
      List.length_nil,Nat.cast_succ,Nat.cast_zero,zero_add,one_mul]
    exact (unit_atom_norm _ _ _ (by simp [gaussianValue,gauss])).le

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
