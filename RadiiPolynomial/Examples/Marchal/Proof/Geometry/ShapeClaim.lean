import RadiiPolynomial.Examples.Marchal.Proof.Geometry.ShapeInterpolation
namespace RadiiPolynomial.Examples.Marchal.Internal.Geometry
open Polynomial Polynomial.Chebyshev
def NegativeShape (y z : Array ℤ) (S : ℕ) : Prop :=
  ∀ s:ℝ, |s|≤1 → (centerPoly y).eval s*(centerPoly z).derivative.eval s-
    (centerPoly z).eval s*(centerPoly y).derivative.eval s ≤ -((S:ℝ)^2)/5

private theorem observe_area (P Q R:ℝ[X]) (h:P*Q.derivative-Q*P.derivative=R)
    (s c:ℝ) (hU:R.eval s≤c) :
    P.eval s*Q.derivative.eval s-Q.eval s*P.derivative.eval s≤c := by
  calc
    _ = (P*Q.derivative-Q*P.derivative).eval s := by simp only [eval_sub,eval_mul]
    _ = R.eval s := congrArg (fun a:ℝ[X]=>a.eval s) h
    _ ≤ _ := hU

theorem negative_shape_from_nodes (y z:Array ℤ) (w:Fin 139→ℤ) (S:ℕ)
    (hn:∀ i:Fin 140,agrees y z w i.val) (hb:witnessBudget w S) : NegativeShape y z S :=
  fun s hs=>observe_area (centerPoly y) (centerPoly z) (witnessFrom w) (area_of_nodes y z w hn)
    s (-((S:ℝ)^2)/5) (witness_upper w S hb s hs)

end RadiiPolynomial.Examples.Marchal.Internal.Geometry
