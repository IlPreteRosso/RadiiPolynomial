import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DecodedNorm
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NumericalHead
import RadiiPolynomial.Examples.Marchal.Proof.Center.HeadAction

/-! Soundness of the signed compact column budget before any
approximation-error transfer. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial
open scoped BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def signedRowOf (A : Array (Array PackedComplex)) (D : Array PackedComplex)
    (q : ℕ) (i : Fin activeRows) : PackedComplex :=
  let a := A[i.val]!
  let c := PackedComplex.ofExpr
    (identityOffset (decide (layout[i.val]! = nearLayout[q]!)))
  packedDot (fun j : Fin activeRows => a[j.val]!) (fun j : Fin activeRows => D[j.val]!) c

def rowNumerator (i : Fin activeRows) (p : PackedComplex) : ℕ :=
  headWeightNum i.val*packedAxis 241 p

private theorem fold_columns {I : Type*} (l : List I)
    (p : I→PackedComplex) (cost : I→PackedComplex→ℕ) (ok : Bool) (n : ℕ) :
    l.foldl (fun (a,b) i => (a && decide (hasRoom (p i)),b+cost i (p i))) (ok,n) =
      (ok && l.all (fun i => decide (hasRoom (p i))), n + (l.map fun i => cost i (p i)).sum) := by
  induction l generalizing ok n with
  | nil => simp
  | cons i l ih => simp [ih,Bool.and_assoc,add_assoc]

theorem packedColumn_readback (A : Array (Array PackedComplex)) (D : Array PackedComplex) (q : ℕ) :
    packedColumnBudget A D q =
      ((List.finRange activeRows).all (fun i => decide (hasRoom (signedRowOf A D q i))),
        ∑ i : Fin activeRows, rowNumerator i (signedRowOf A D q i)) := by
  change (List.finRange activeRows).foldl
    (fun (a,b) i => (a && decide (hasRoom (signedRowOf A D q i)),
      b+rowNumerator i (signedRowOf A D q i))) (true,0) = _
  rw [fold_columns]
  simp only [Bool.true_and,zero_add,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem packedColumn_hasRoom (A : Array (Array PackedComplex)) (D : Array PackedComplex)
    (q : ℕ) (h : (packedColumnBudget A D q).1=true) (i : Fin activeRows) :
    hasRoom (signedRowOf A D q i) := by
  rw [packedColumn_readback] at h
  exact of_decide_eq_true (List.all_eq_true.mp h i (by simp))

def decodedColumn (row : Fin activeRows → CExpr) : Head :=
  WithLp.toLp 1 (fun i => (realHeadWeight i:ℂ) • pDecoded (row i) 120 (returnGrid^2))

theorem norm_decodedColumn_le (row : Fin activeRows → CExpr)
    (A : Array (Array PackedComplex)) (D : Array PackedComplex) (q : ℕ)
    (hr : ∀ i, (row i).re.poly.natDegree<241) (hi : ∀ i, (row i).im.poly.natDegree<241)
    (hrow : ∀ i, PackedComplex.ofExpr (row i) = signedRowOf A D q i)
    (hroom : (packedColumnBudget A D q).1 = true) :
    ‖decodedColumn row‖ ≤
       ((packedColumnBudget A D q).2:ℝ)/
         ((headWeightDenom:ℝ)*(returnGrid:ℝ)^2) := by
  rw [sumNorm (decodedColumn row),packedColumn_readback]
  simp only [Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have he : hasRoom (PackedComplex.ofExpr (row i)) :=
    (hrow i) ▸ packedColumn_hasRoom A D q hroom i
  have hb := norm_packed_row_le (row i) 120 (returnGrid^2) 241 (hr i) (hi i) he
  change ‖(realHeadWeight i:ℂ) • pDecoded (row i) 120 (returnGrid^2)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (realHeadWeight_pos i)]
  refine (mul_le_mul_of_nonneg_left hb (realHeadWeight_pos i).le).trans ?_
  change realHeadWeight i*(↑(packedAxis 241 (PackedComplex.ofExpr (row i))) /
      ↑(returnGrid^2)) ≤
    ↑(headWeightNum i.val*packedAxis 241 (signedRowOf A D q i)) /
      (↑headWeightDenom*(returnGrid:ℝ)^2)
  rw [←hrow i,Nat.cast_mul,weightNum_eq,Nat.cast_pow]
  apply le_of_eq
  generalize (headWeightNum i.val:ℝ)=a
  generalize (packedAxis 241 (PackedComplex.ofExpr (row i)):ℝ)=b
  generalize hc : (headWeightDenom:ℝ)=c
  generalize (returnGrid:ℝ)^2=d
  have hc0 : c≠0 := by rw [←hc]; norm_num [headWeightDenom]
  simp only [div_eq_mul_inv,mul_inv_rev]
  rw [show c*realHeadWeight i*b*(d⁻¹*c⁻¹)=c*c⁻¹*(realHeadWeight i*(b*d⁻¹)) by ring,
    mul_inv_cancel₀ hc0,one_mul]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
