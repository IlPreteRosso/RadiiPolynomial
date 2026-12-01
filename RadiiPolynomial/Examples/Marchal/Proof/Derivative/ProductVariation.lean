import RadiiPolynomial.Examples.Marchal.Proof.Center.LiteralRows

/-! Product-rule variation using the same paired multiplication
estimate as the literal residual. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.ResidualPerturbation

structure LinearizedPair {R : Type*} [NormedCommRing R]
    (f g df dg : R) (distance direction height slope variation : ℝ) : Prop where
  values : PairBound f g distance height slope
  derivatives : PairBound df dg distance (slope*direction) (variation*direction)

theorem LinearizedPair.mul {R : Type*} [NormedCommRing R]
    {f F df dF g G dg dG : R} {d H m s c n t b : ℝ}
    (u : LinearizedPair f F df dF d H m s c)
    (v : LinearizedPair g G dg dG d H n t b) :
    LinearizedPair (f*g) (F*G) (f*dg+g*df) (F*dG+G*dF)
      d H (m*n) (s*n+m*t) (2*s*t+m*b+n*c) := by
  refine ⟨u.values.mul v.values,?_⟩
  have h := (u.values.mul v.derivatives).add (v.values.mul u.derivatives)
  convert h using 1 <;> ring

end RadiiPolynomial.Examples.Marchal.Internal.Validation
