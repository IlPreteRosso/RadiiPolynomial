import RadiiPolynomial.Examples.Marchal.Proof.Derivative.CompactReturn
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.SignedDecode
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadBudgetSound

/-! The decoded signed compact column is the actual weighted action
of the compact inverse on the rounded derivative column. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

def inverseCell (i j : Fin activeRows) : CExpr :=
  compactInverse (sourceGroups[i.val/32]!).2.2 (i.val%32) j.val

theorem inverseCell_decodes (i j : Fin activeRows) :
    pDecoded (inverseCell i j) 20 returnGrid=compactParam i j := by
  unfold inverseCell compactInverse
  rw [pDecoded_table _ (by simp)]
  unfold compactParam paramSynth
  simp only [Array.size_ofFn]
  apply Finset.sum_congr rfl
  intro n hn
  have hN : ((n:ℤ)-20).natAbs≤20 := by have h:=Finset.mem_range.mp hn; omega
  simp [Finset.mem_range.mp hn,roundMatCoeff,hN,div_eq_mul_inv,mul_comm]

def decodeDerivativeInput (D : Fin activeRows → CExpr) : Head :=
  WithLp.toLp 1 (fun i => (realHeadWeight i:ℂ) • pDecoded (D i) 100 returnGrid)

def signedExpressionColumn (D : Fin activeRows → CExpr) (q : ℕ)
    (i : Fin activeRows) : CExpr :=
  dotExpr (inverseCell i) D
    (identityOffset (decide (layout[i.val]! = nearLayout[q]!)))

def headDirectionMask (q : ℕ) : Head :=
  WithLp.toLp 1 (fun i =>
    if layout[i.val]! = nearLayout[q]! then (realHeadWeight i:ℂ) • (1:Parameters) else 0)

theorem decoded_compactDot (D : Fin activeRows → CExpr) (q : ℕ) :
    decodedColumn (signedExpressionColumn D q) =
      WithLp.toLp 1 (compactMatrix.mulVec (decodeDerivativeInput D).ofLp) -
        headDirectionMask q := by
  ext i
  have hsum :
      compactMatrix.mulVec (decodeDerivativeInput D).ofLp i =
        (realHeadWeight i:ℂ) • (∑ j : Fin activeRows,
          pDecoded (inverseCell i j) 20 returnGrid*pDecoded (D j) 100 returnGrid) := by
    rw [Matrix.mulVec,dotProduct,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inverseCell_decodes]
    change ((weightRatio i j:ℂ) • compactParam i j)*
      ((realHeadWeight j:ℂ) • pDecoded (D j) 100 returnGrid) = _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    have he : (weightRatio i j:ℂ)*(realHeadWeight j:ℂ)=(realHeadWeight i:ℂ) := by
      rw [←Complex.ofReal_ratCast,weightRatio_eq]
      push_cast
      exact div_mul_cancel₀ _ (by exact_mod_cast (realHeadWeight_pos j).ne')
    rw [he]
  change (realHeadWeight i:ℂ) • pDecoded (signedExpressionColumn D q i) 120 (returnGrid^2) =
    compactMatrix.mulVec (decodeDerivativeInput D).ofLp i - headDirectionMask q i
  rw [signedExpressionColumn,show (120:ℕ)=20+100 by decide,
    show returnGrid^2=returnGrid*returnGrid by ring,dotDecoded,hsum]
  rw [show returnGrid*returnGrid=returnGrid^2 by ring,identityOffset_value]
  unfold headDirectionMask
  by_cases hi : layout[i.val]! = nearLayout[q]!
  · simp [hi,smul_add,sub_eq_add_neg,add_comm]
  · simp [hi]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
