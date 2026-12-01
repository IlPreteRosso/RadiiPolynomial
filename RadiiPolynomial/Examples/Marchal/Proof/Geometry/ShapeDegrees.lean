import RadiiPolynomial.Examples.Marchal.Proof.Geometry.PolynomialValues
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open Polynomial Polynomial.Chebyshev
noncomputable section
theorem cheb_degree (a:Array ℤ) : (centerPoly a).natDegree≤69 := by
  unfold centerPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ i.isLt)
theorem witness_degree (w:Fin 139→ℤ) : (witnessFrom w).natDegree≤138 := by
  unfold witnessFrom
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ i.isLt)

theorem wronskian_degree (P Q:ℝ[X]) (hp:P.natDegree≤69) (hq:Q.natDegree≤69) :
    (P*Q.derivative - Q*P.derivative).natDegree≤138 :=
  (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add hp ((natDegree_derivative_le Q).trans ((Nat.sub_le _ _).trans hq))))
    (natDegree_mul_le.trans (Nat.add_le_add hq ((natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hp)))))

def shapeNode (i:Fin 140):ℝ:=((i.val:ℤ):ℝ)
theorem shapeNode_inj:Function.Injective shapeNode := by
  intro i j e;change ((i.val:ℤ):ℝ)=((j.val:ℤ):ℝ) at e
  exact Fin.ext (by exact_mod_cast e)

theorem polynomialFrom140 (P Q:ℝ[X]) (hp:P.natDegree≤138) (hq:Q.natDegree≤138)
    (h:∀ i:Fin 140,P.eval (shapeNode i)=Q.eval (shapeNode i)) : P=Q :=
  eq_of_natDegree_lt_card_of_eval_eq P Q shapeNode_inj h ((max_le hp hq).trans_lt (by norm_num))

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
