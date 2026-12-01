# Validation of the regenerated pinched chart

Write \(G\) for the steady Fourier–Chebyshev equation after applying
the supplied finite inverse on spatial modes through 20 and the
inverse Laplacian on higher modes. On the tail, their composition
with the Laplacian is the identity. This gives a bounded derivative
on the complete real, reflection-fixed coefficient space.

For the supplied center \(\bar u\), the validation uses
\[
 \|G(\bar u)\|\le 0.0000112,\qquad
 \|I-DG(\bar u)\|\le 0.4,\qquad
 \|DG(u)-DG(\bar u)\|\le2400\|u-\bar u\|
\]
on the radius-\(0.0000411693\) ball. The first bound uses the signed
residual of the actual decoded center, including the finite inverse
and the diagonal tail. The second uses spatial input columns \(0\)
through \(60\), together with the multiplier's spatial bandwidth
\(40\) for the higher input modes. A parameter shift preserves the
coefficient norm, so the bounds on these spatial columns control
the full derivative on the two parameter axes.

Lean reads the center and inverse from the two dyadic input tables.
It reconstructs the residual, derivative multiplier and eight exceptional
columns, then verifies their signed coefficients by exact integer polynomial
identities before using them in the coefficient algebra. The transfer estimates account for the
grid and for the rational approximation to \(\pi^2\). The variation
bound uses the Banach-algebra estimate on
\(u^2-\bar u^2=(u-\bar u)(u+\bar u)\).

The radial theorem gives a zero of \(G\) in the stated open ball.
The derivative defect bound also implies surjectivity of the normalized
preconditioner. On the tail it is the identity. On the head it is a
square linear map over the commutative real even parameter algebra.
This head is finitely generated over a commutative ring, so its
surjective endomorphism is injective by the Orzech property. Consequently the zero of \(G\) solves the
original mode equation.

Partial evaluation at a point of the parameter square commutes with
multiplication and with the spatial mode equation. The equation
supplies the second summable Fourier moment. Termwise differentiation
then gives the classical equation and a \(C^2\) profile. Its evenness
and period two give the two Neumann conditions. Every parameter in
the region has a preimage in the square. Since partial evaluation
is contractive and the integral takes the zeroth spatial mode, the
coefficient radius also bounds the error in the integral.

The enclosure refers to the supplied order-24 center. For the source
equation and the pinched parameter map, see §4.1, equations (54)–(57)
and Figures 6–7. [Breden and Hénot, *Efficient Rigorous Continuation
via Chebyshev Series Expansion I*](https://arxiv.org/html/2609.22689v1#S4.SS1).
