import RadiiPolynomial.Examples.Marchal.Proof.Geometry.WitnessSampling
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open Polynomial
private theorem eval_wronskian (P Q:ℝ[X]) (u:ℝ) :
    (P*Q.derivative-Q*P.derivative).eval u=P.eval u*Q.derivative.eval u-Q.eval u*P.derivative.eval u := by simp only [eval_sub,eval_mul]

theorem node_eval (y z:Array ℤ) (w:Fin 139→ℤ) (k:ℤ)
    (h:(atNode y k).1*(atNode z k).2-(atNode z k).1*(atNode y k).2=
      ∑ j:Fin 139,w j*(tPair k j.val).2) :
    (centerPoly y*(centerPoly z).derivative-centerPoly z*(centerPoly y).derivative).eval (k:ℝ) =
    (witnessFrom w).eval (k:ℝ) :=
  (eval_wronskian (centerPoly y) (centerPoly z) (k:ℝ)).trans
    (@cast_area (atNode y k).1 (atNode z k).2 (atNode z k).1 (atNode y k).2
      (∑ j:Fin 139,w j*(tPair k j.val).2)
      ((centerPoly y).eval (k:ℝ)) ((centerPoly z).derivative.eval (k:ℝ))
      ((centerPoly z).eval (k:ℝ)) ((centerPoly y).derivative.eval (k:ℝ))
      ((witnessFrom w).eval (k:ℝ)) (center_node_value y k).1 (center_node_value z k).2
      (center_node_value z k).1 (center_node_value y k).2 (witness_eval w k) h)

end RadiiPolynomial.Examples.Marchal.Internal.Geometry
