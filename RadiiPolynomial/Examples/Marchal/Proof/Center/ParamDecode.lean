import RadiiPolynomial.Examples.Marchal.Proof.Center.BivSum
import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

/-! The signed matrix identity as multiplication in the actual parameter
coefficient algebra, with Laurent normalization retained. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Center
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.PackedPolynomial
open Polynomial
open Complex (I)
open scoped Polynomial BigOperators

noncomputable section

def pAtom (k : ℤ) : Parameters := single k (1:ℂ)

def pScalar : ℂ →+* Parameters := algebraMap ℂ Parameters

theorem pAtom_add (k l : ℤ) : pAtom (k+l) = pAtom k*pAtom l := by
  simp [pAtom,single_mul_single]

theorem pAtom_pow (k : ℕ) : pAtom 1 ^ k = pAtom (k:ℤ) := by
  simp [pAtom,single_pow]

theorem pScalar_single (c a : ℂ) (k : ℤ) :
    pScalar c * (single k a : Parameters) = single k (c*a) := by
  rw [pScalar,← Algebra.smul_def,single_smul k a,smul_smul,← single_smul]

def pEval : ℤ[X] →+* Parameters := eval₂RingHom (Int.castRingHom Parameters) (pAtom 1)

def pPair (e : CExpr) : Parameters := pEval e.re.poly + pScalar I * pEval e.im.poly

theorem pPair_add (e f : CExpr) : pPair (e.add f) = pPair e + pPair f := by
  simp only [pPair,CExpr.add,Expr.poly,map_add]
  ring

theorem pPair_mul (e f : CExpr) : pPair (e.mul f) = pPair e*pPair f := by
  have h : pScalar I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  simp [pPair,CExpr.mul,Expr.poly,constMul]
  linear_combination -(pEval e.im.poly * pEval f.im.poly)*h

def pDecoded (e : CExpr) (t d : ℕ) : Parameters :=
  pScalar ((d:ℂ)⁻¹) * pAtom (-(t:ℤ))*pPair e

theorem pDecoded_add (e f : CExpr) (t d : ℕ) :
    pDecoded (e.add f) t d = pDecoded e t d + pDecoded f t d := by
  simp only [pDecoded,pPair_add,mul_add]

theorem pDecoded_mul (e f : CExpr) (t s d a : ℕ) :
    pDecoded (e.mul f) (t+s) (d*a) = pDecoded e t d * pDecoded f s a := by
  simp only [pDecoded,pPair_mul,Nat.cast_mul,mul_inv_rev,map_mul,Nat.cast_add,neg_add,pAtom_add]
  ring

private theorem fold_decoded {α : Type*} (l : List α) (f : α → CExpr)
    (init : CExpr) (t d : ℕ) :
    pDecoded (l.foldl (fun acc j => acc.add (f j)) init) t d =
      pDecoded init t d + (l.map fun j => pDecoded (f j) t d).sum := by
  induction l generalizing init with
  | nil => simp
  | cons j l ih => simp [List.foldl_cons,ih,pDecoded_add,add_assoc]

theorem pDecoded_head (A : Array (ℤ×ℤ)) (i : ℕ) :
    pDecoded (headFormula A i) 140 (scaleNat*commonDenom) =
      ((List.finRange activeRows).map fun j =>
        pDecoded (inverseExpr A i j.val) 20 scaleNat *
          pDecoded headInputs[j.val]! 120 commonDenom).sum := by
  unfold headFormula
  rw [fold_decoded]
  simp only [show 140=20+120 by decide, pDecoded_mul]
  simp [pDecoded,zeroExpr,pPair,Expr.poly]

theorem degree_table_lt (a : Array ℤ) (ha : a.size ≠ 0) :
    (expressionTable a).poly.natDegree < a.size := by
  have hs : (expressionTable a).poly.natDegree ≤ a.size-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coefficient_table,Array.getElem?_eq_none (by omega)]
    rfl
  omega

theorem pEval_table (a : Array ℤ) (ha : a.size ≠ 0) :
    pEval (expressionTable a).poly =
      ∑ i ∈ Finset.range a.size, (single (i:ℤ) ((a[i]?.getD 0 : ℤ):ℂ) : Parameters) := by
  unfold pEval
  rw [coe_eval₂RingHom,eval₂_eq_sum_range' _ (degree_table_lt a ha)]
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficient_table,pAtom_pow,pAtom]
  rw [show (Int.castRingHom Parameters) (a[i]?.getD 0) =
      pScalar ((a[i]?.getD 0:ℤ):ℂ) by simp [pScalar]]
  rw [pScalar_single,mul_one]

private theorem add_single (k : ℤ) (a b : ℂ) :
    (single k a : Parameters)+single k b = single k (a+b) := by
  rw [single_smul k a,single_smul k b,single_smul k (a+b),add_smul]

theorem pDecoded_table (a : Array (ℤ×ℤ)) (ha : a.size≠0) (t d : ℕ) :
    pDecoded (witnessExpr a) t d =
      ∑ i ∈ Finset.range a.size, single ((i:ℤ)-t)
        ((d:ℂ)⁻¹ * gauss (a[i]?.getD (0,0)).1 (a[i]?.getD (0,0)).2) := by
  simp only [pDecoded,pPair,witnessExpr]
  have hr : (a.map Prod.fst).size ≠ 0 := by simpa only [Array.size_map] using ha
  have hi : (a.map Prod.snd).size ≠ 0 := by simpa only [Array.size_map] using ha
  rw [pEval_table _ hr,pEval_table _ hi]
  simp only [Array.size_map]
  rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  have hz := Finset.mem_range.mp hi'
  simp only [Array.getElem?_map,Array.getElem?_eq_getElem hz,Option.map_some,Option.getD_some]
  rw [pScalar_single,add_single,mul_assoc,pAtom,single_mul_single,one_mul,pScalar_single]
  simp only [gauss]
  rw [show -(t:ℤ)+(i:ℤ) = (i:ℤ)-t by omega]

end
end RadiiPolynomial.Examples.Marchal.Internal.Center
