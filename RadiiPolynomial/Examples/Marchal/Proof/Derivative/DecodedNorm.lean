import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PackedAction
import RadiiPolynomial.Examples.Marchal.Proof.Center.ParamDecode
import RadiiPolynomial.Examples.Marchal.Proof.Center.TypedTail

/-! The axiswise integer budget of a signed packed row bounds its
actual Laurent-parameter coefficient norm. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open Polynomial
open Complex (I)
open scoped Polynomial BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

theorem pEval_sum (p : ℤ[X]) (n : ℕ) (hn : p.natDegree<n) :
    pEval p = ∑ k ∈ Finset.range n, (single (k:ℤ) ((p.coeff k:ℤ):ℂ) : Parameters) := by
  unfold pEval
  rw [coe_eval₂RingHom,eval₂_eq_sum_range' _ hn]
  apply Finset.sum_congr rfl
  intro k _
  rw [pAtom_pow,pAtom]
  rw [show (Int.castRingHom Parameters) (p.coeff k) =
      pScalar ((p.coeff k:ℤ):ℂ) by simp [pScalar]]
  rw [pScalar_single,mul_one]

private theorem single_sum_two (k : ℤ) (a b : ℂ) :
    (single k a:Parameters)+single k b=single k (a+b) := by
  rw [single_smul k a,single_smul k b,single_smul k (a+b),add_smul]

theorem pDecoded_sum (e : CExpr) (offset den width : ℕ)
    (hr : e.re.poly.natDegree<width) (hi : e.im.poly.natDegree<width) :
    pDecoded e offset den = ∑ k ∈ Finset.range width,
      single ((k:ℤ)-offset) ((den:ℂ)⁻¹*gauss (e.re.poly.coeff k) (e.im.poly.coeff k)) := by
  rw [pDecoded,pPair,pEval_sum _ _ hr,pEval_sum _ _ hi]
  rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pScalar_single,single_sum_two,mul_assoc,pAtom,single_mul_single,one_mul,pScalar_single]
  rw [show -(offset:ℤ)+(k:ℤ)=(k:ℤ)-offset by omega]
  rfl

theorem norm_pDecoded_le (e : CExpr) (offset den width : ℕ)
    (hr : e.re.poly.natDegree<width) (hi : e.im.poly.natDegree<width) :
    ‖pDecoded e offset den‖ ≤
      ((∑ k ∈ Finset.range width, ((e.re.poly.coeff k).natAbs+(e.im.poly.coeff k).natAbs) : ℕ):ℝ)/
        (den:ℝ) := by
  rw [pDecoded_sum _ _ _ _ hr hi,Nat.cast_sum,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_single,WeightedScalar.fiberTrivialization_weight]
  change ‖(den:ℂ)⁻¹*gauss (e.re.poly.coeff i) (e.im.poly.coeff i)‖*1≤_
  rw [mul_one,norm_mul,norm_inv,show ‖(den:ℂ)‖=(den:ℝ) by simp,div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_add] using norm_gauss_le (e.re.poly.coeff i) (e.im.poly.coeff i)

theorem norm_packed_row_le (e : CExpr) (offset den width : ℕ)
    (hr : e.re.poly.natDegree<width) (hi : e.im.poly.natDegree<width)
    (h : hasRoom (PackedComplex.ofExpr e)) :
    ‖pDecoded e offset den‖ ≤ (packedAxis width (PackedComplex.ofExpr e):ℝ)/(den:ℝ) := by
  rw [packedAxis_eq _ _ h]
  exact norm_pDecoded_le _ _ _ _ hr hi

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
