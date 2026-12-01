import RadiiPolynomial.Examples.Marchal.Proof.Derivative.DecodedNorm
import RadiiPolynomial.Examples.Marchal.Proof.Center.GammaParam
import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NumericalHead

/-! Algebraic decoding of the signed compact dot product and its degree
bound. The signed identity lives at the true Laurent offset. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
open RadiiPolynomial.PackedPolynomial RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open Polynomial
open scoped Polynomial BigOperators

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 750000

def DegreeBound (e : CExpr) (n : ℕ) : Prop :=
  e.re.poly.natDegree≤n ∧ e.im.poly.natDegree≤n

theorem DegreeBound.add {a b : CExpr} {m n : ℕ} (ha : DegreeBound a m)
    (hb : DegreeBound b n) : DegreeBound (a.add b) (max m n) := by
  exact ⟨natDegree_add_le _ _ |>.trans (max_le_max ha.1 hb.1),
    natDegree_add_le _ _ |>.trans (max_le_max ha.2 hb.2)⟩

theorem DegreeBound.mul {a b : CExpr} {m n : ℕ} (ha : DegreeBound a m)
    (hb : DegreeBound b n) : DegreeBound (a.mul b) (m+n) := by
  have hmul {a b : Expr} (ha : a.poly.natDegree≤m) (hb : b.poly.natDegree≤n) :
      (a.poly*b.poly).natDegree≤m+n := natDegree_mul_le.trans (add_le_add ha hb)
  unfold DegreeBound CExpr.mul
  simp only [Expr.poly,constMul]
  exact ⟨(natDegree_add_le _ _).trans <| max_le (hmul ha.1 hb.1) <|
    (natDegree_mul_le).trans (by simpa only [natDegree_C,zero_add] using hmul ha.2 hb.2),
    (natDegree_add_le _ _).trans (max_le (hmul ha.1 hb.2) (hmul ha.2 hb.1))⟩

theorem dotDegree {m a b : ℕ} (x y : Fin m→CExpr) (c : CExpr)
    (hx : ∀ i, DegreeBound (x i) a) (hy : ∀ i, DegreeBound (y i) b)
    (hc : DegreeBound c (a+b)) : DegreeBound (dotExpr x y c) (a+b) := by
  unfold dotExpr
  induction List.finRange m generalizing c with
  | nil => exact hc
  | cons i t ih =>
    rw [List.foldl_cons]
    apply ih
    simpa only [max_self] using hc.add ((hx i).mul (hy i))

theorem dotDecoded {m : ℕ} (x y : Fin m→CExpr) (c : CExpr)
    (a b d e : ℕ) :
    pDecoded (dotExpr x y c) (a+b) (d*e) =
      pDecoded c (a+b) (d*e)+
        ∑ j : Fin m, pDecoded (x j) a d*pDecoded (y j) b e := by
  unfold dotExpr
  have h (l : List (Fin m)) (C : CExpr) :
      pDecoded (l.foldl (fun z i => z.add ((x i).mul (y i))) C) (a+b) (d*e) =
        pDecoded C (a+b) (d*e) + (l.map fun j => pDecoded (x j) a d*pDecoded (y j) b e).sum := by
    induction l generalizing C with
    | nil => simp
    | cons j l ih => simp only [List.foldl_cons,ih,pDecoded_add,pDecoded_mul,List.map_cons,
        List.sum_cons,add_assoc]
  rw [h]
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem identityOffset_Degree (e : Bool) : DegreeBound (identityOffset e) 240 := by
  cases e
  · simp [identityOffset,DegreeBound,Expr.poly]
  · simp [identityOffset,DegreeBound,Expr.poly,natDegree_mul_X_pow]

theorem identityOffset_value (e : Bool) :
    pDecoded (identityOffset e) 120 (returnGrid^2) = if e then (-1:Parameters) else 0 := by
  cases e
  · simp [identityOffset,pDecoded,pPair,pEval,Expr.poly]
  · simp only [identityOffset,ite_true,pDecoded,pPair,Expr.poly,map_mul,map_pow,
      map_zero,mul_zero,add_zero,Nat.cast_pow]
    rw [pEval_C,pEval_X,pAtom_pow,Int.cast_neg,Int.cast_pow]
    simp only [Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat]
    have hz : (2:ℂ)^52≠0 := pow_ne_zero _ (by norm_num)
    generalize (2:ℂ)^52=z at hz ⊢
    rw [show pScalar ((z^2)⁻¹)*pAtom (-120)*(pScalar (-(z^2))*pAtom (120:ℤ)) =
        (pScalar ((z^2)⁻¹)*pScalar (-(z^2)))*(pAtom (-120)*pAtom (120:ℤ)) by ring]
    rw [← pAtom_add,show (-120:ℤ)+120=0 by decide,pAtom,←one_eq_single_zero,mul_one,
      ←map_mul,mul_neg,inv_mul_cancel₀ (pow_ne_zero _ hz),map_neg,map_one]

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
