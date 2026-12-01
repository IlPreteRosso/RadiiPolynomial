import RadiiPolynomial.Examples.Marchal.Proof.Geometry.RecSound
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open RadiiPolynomial.Examples.Marchal.Internal.Residual Polynomial Polynomial.Chebyshev
noncomputable section
set_option maxRecDepth 2048
def centerPoly (a:Array ℤ) : ℝ[X] := ∑ i:Fin 70,C ((a[i.val]!:ℤ):ℝ)*U ℝ i.val
def witnessFrom (c:Fin 139→ℤ) : ℝ[X] := ∑ i:Fin 139,C ((c i:ℤ):ℝ)*T ℝ i.val
theorem center_node_value (a:Array ℤ) (x:ℤ) :
    ((atNode a x).1:ℝ)=(centerPoly a).eval (x:ℝ) ∧ ((atNode a x).2:ℝ)=(centerPoly a).derivative.eval (x:ℝ) := by
  have hs₁ (f:Fin 70→ℤ×ℤ) : (∑ i,f i).1=∑ i,(f i).1 := map_sum (AddMonoidHom.fst ℤ ℤ) f Finset.univ
  have hs₂ (f:Fin 70→ℤ×ℤ) : (∑ i,f i).2=∑ i,(f i).2 := map_sum (AddMonoidHom.snd ℤ ℤ) f Finset.univ
  simp only [atNode,hs₁,hs₂,Int.cast_sum,Int.cast_mul,centerPoly,eval_finsetSum,
    derivative_sum,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
  constructor <;> (apply Finset.sum_congr rfl;intro i _)
  · rw [(uPair_sound x i.val).2.1]
  · rw [(uPair_sound x i.val).2.2.2]

end
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
