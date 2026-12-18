import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation
import RadiiPolynomial.Algebra.Polynomial.CompPoly.System
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Convolution
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Univariate
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Derivative
import RadiiPolynomial.Algebra.Polynomial.CompPoly.WeightedL1
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Laurent
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Finite
import RadiiPolynomial.Algebra.Polynomial.CompPoly.FiniteConvolution
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Chebyshev
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Bounds
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Chebyshev.Bounds

/-!
# CompPoly API

Public facade for the generic computable AST, Taylor coefficients, finite Laurent
coefficients, and stored Chebyshev semantics.
Import `CompPoly.Core` when only syntax, computation, or generic algebra evaluation is needed.
`CompPoly.Convolution` interprets the same syntax on raw coefficient families by discrete convolution.
`CompPoly.FiniteConvolution` identifies that interpretation at finitely supported data with the
exact finite evaluator `evalFin`.
`CompPoly.Univariate` gives the map `x ↦ P(x) - b` of a univariate polynomial on a normed
commutative real algebra and its derivative (left multiplication by `P′(x)`).
`CompPoly.Derivative` gives the derivative of an evaluation on `R^L` (the gradient row `gradCLM`)
and of a polynomial system on `R^n` (the Jacobian `jacCLM`), over any normed commutative real
algebra `R`.
Import `CompPoly.Laurent` for computable finite Laurent and symmetric-array evaluation;
`CompPoly.Chebyshev` adds correctness in the completed algebra and differentiation.
`CompPoly.Bounds` and `CompPoly.Chebyshev.Bounds` read certificate constants (norm,
Lipschitz, derivative operator norm, derivative Lipschitz) off the syntax tree.
-/
