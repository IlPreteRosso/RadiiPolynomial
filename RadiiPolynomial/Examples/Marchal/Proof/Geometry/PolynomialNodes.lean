import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeDegrees
import RadiiPolynomial.Examples.Marchal.Proof.Geometry.NodeArithmetic
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open Polynomial
theorem area_of_nodes (y z:Array ℤ) (w:Fin 139→ℤ)
    (nodes:∀ i:Fin 140,agrees y z w i.val) :
    centerPoly y*(centerPoly z).derivative-centerPoly z*(centerPoly y).derivative=witnessFrom w :=
  polynomialFrom140 _ _ (wronskian_degree (centerPoly y) (centerPoly z) (cheb_degree y) (cheb_degree z))
    (witness_degree w) (fun i => node_eval y z w (i.val:ℤ) (nodes i))
end RadiiPolynomial.Examples.Marchal.Internal.Geometry
