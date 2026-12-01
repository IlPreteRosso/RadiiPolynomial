import RadiiPolynomial.Examples.Marchal.Proof.Center.RawSynthesis
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadReturn
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadAtRaw

/-! The tail part of Y in the actual coefficient norm. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.FamilySymmetry
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.Examples.Marchal.Internal.ContinuationTail
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096

theorem norm_gauss_le (a b : ℤ) : ‖gauss a b‖ ≤ (a.natAbs+b.natAbs : ℝ) := by
  have h (z : ℤ) : ‖(z:ℂ)‖ = (z.natAbs:ℝ) := by
    rw [Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
  unfold gauss
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,h,h]

def finiteTailCost (j : Fin 10) (p : ℤ×ℤ) : ℚ :=
  if p.1.natAbs ≤ 70 then 0 else
    ((11/10:ℚ)^p.1.natAbs) * ((rawCoeff j p.1 p.2).1.natAbs+(rawCoeff j p.1 p.2).2.natAbs) /
      ((commonDenom:ℚ)*71)

private theorem tail_single_bound (j : Fin 10) (p : ℤ×ℤ) :
    ‖tailDiag (single p (rawValue j p) : Family)‖ ≤ (finiteTailCost j p:ℝ) := by
  rw [tailDiag,diagCLM_single,norm_single,WeightedScalar.fiberTrivialization_weight]
  rw [show prodWeight timeWeight parameterWeight p = timeWeight p.1 by
    change timeWeight p.1 * 1 = timeWeight p.1
    rw [mul_one]]
  unfold finiteTailCost
  by_cases h : p.1.natAbs ≤ 70
  · have hz : tailSymbol p.1=0 := by
      unfold tailSymbol
      rw [ite_eq_right (by omega)]
    simp [h,hz]
  · rw [ite_eq_right h]
    have hp : (0:ℝ) ≤ timeWeight p.1 := PosWeight.weight_nonneg _
    have hd : (0:ℝ) ≤ (commonDenom:ℝ) := by positivity
    have hw : timeWeight p.1 = (11/10:ℝ)^p.1.natAbs := by rfl
    have hr : ‖rawValue j p‖ ≤
        ((rawCoeff j p.1 p.2).1.natAbs+(rawCoeff j p.1 p.2).2.natAbs : ℝ)/(commonDenom:ℝ) := by
      unfold rawValue
      rw [norm_mul,norm_inv]
      have hh : ‖(commonDenom:ℂ)‖ = (commonDenom:ℝ) := by simp
      rw [hh,div_eq_mul_inv,mul_comm ((commonDenom:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right (norm_gauss_le _ _) (inv_nonneg.mpr hd)
    push_cast
    rw [norm_mul,← hw]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul (tailSymbol_bound p.1) hr (norm_nonneg _) (by norm_num)) hp |>.trans ?_
    ring_nf
    exact le_rfl

/-- Same finite rectangle as the compiled residual, with the zeroed head. -/
def rowTailCost (j : Fin 10) : ℚ :=
  let (k,n) := rawDimensions[j.val]!
  ∑ b ∈ Finset.range (2*n+1), ∑ a ∈ Finset.range (2*k+1),
    finiteTailCost j (signedIndex k n a b)

theorem norm_tailDiag_rawApprox_le (j : Fin 10) :
    ‖tailDiag (rawApprox j)‖ ≤ (rowTailCost j:ℝ) := by
  rw [rawApprox_synthesis, map_sum]
  unfold rowTailCost
  simp only [rawDimensions_at, Rat.cast_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => tail_single_bound j _)

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
