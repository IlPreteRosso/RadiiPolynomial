# RadiiPolynomial

RadiiPolynomial is a Lean library on Mathlib for computer-assisted proofs by the radii-polynomial method. From an equation, a finite approximation, and finitely many checked inequalities, it certifies a zero in a Banach space within an explicit ball (and, under the contraction hypotheses, shows it is the only zero there); for initial-value and Fourier problems, realization theorems return functions solving the equation.

A proof walks one route from finite data to a theorem. Choosing a representation and normed space (for sequences, with a weight chosen so that the series converge) fixes the norm in which every estimate must hold. Around an approximate zero in that space, choosing a ball or box and a preconditioner $A$ for the map $F$ obliges the proof to establish fixed-point bounds on that region; when linear $A$ is injective, only $0$ lies in its kernel, so $A(F(\tilde x)) = 0$ implies $F(\tilde x) = 0$, while without injectivity the raw equations need their own proof. For numerical certificates, computer-decided rational inequalities supply those estimates once soundness lemmas turn them into real norm bounds, including any tail. Where a realization theorem is proved, it carries the certified coefficient zero back to a solution of the original equation, while uniqueness among functions requires a separate proof beyond the coefficient ball. Bounds belong to the problem; the structure connecting these steps is shared across problems.

## One problem from start to end

Consider $\dot x = x^2 - x$, $x(0) = \tfrac12$, solved by a Taylor series about $t = 0$ in [Example 8.1](RadiiPolynomial/Examples/IVP/Taylor/Example81). In $\ell^1_\nu(\mathbb N)$ with $\lVert a\rVert = \sum_n \lvert a_n\rvert\,\nu^n$ and $\nu = 1$, set

$$
F(a)_0 = a_0 - \tfrac12,\qquad F(a)_{n+1} = (n+1)\,a_{n+1} - (a * a - a)_n,\qquad G = A \circ F,
$$

with $*$ the Cauchy product and $A$ the example's approximate inverse.

First, [`Example81.Cert.main_theorem`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Certificate.lean) proves exactly one $\tilde x$ in the closed ball of radius $1/10$ about $\bar a$ satisfies $G(\tilde x) = 0$. Second, [`Example81.Cert.analytic_existsUnique`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Analytic.lean) proves there is $u$ on $(-1, 1)$ with $u(0) = \tfrac12$, $u' = u^2 - u$, and $\lvert u(t)\rvert \le R = \lVert\bar a\rVert + \tfrac1{10}$, equal to every $v$ with $v(0) = \tfrac12$ and $v' = v^2 - v$ on $(-1, 1)$ (no bound on $v$ assumed). The series $\sum_n \tilde x_n t^n$ supplies $u$ (`Example81.Cert.x_analytic_isBallSolution`) and is [real analytic on $(-1, 1)$](RadiiPolynomial/Examples/IVP/Taylor/Example81/Analyticity.lean) (`Example81.Cert.logistic_analyticOnNhd`).

The example chooses $\tfrac12$, $\bar a$, radius $1/10$, and weight $\nu = 1$; the weight sets $(-\nu, \nu)$, and the existence theorem accepts any $R \ge \lVert\tilde x\rVert$, here $\lVert\bar a\rVert + \tfrac1{10}$.

```mermaid
flowchart TD
  C["finite rational checks<br/>(5 decide +kernel, 1 native_decide)"]
  B["bounds Y₀, Z₀, Z₁, Z₂ on G"]
  Z["one x̃ with G(x̃) = 0 in the ball"]
  F["F(x̃) = 0"]
  S["u(t) = Σ x̃ₙ tⁿ solves IVP on (−1, 1)"]
  U["every solution with same initial value equals u on (−1, 1)"]
  C -->|"soundness: rational to real"| B
  B -->|"radii-polynomial theorem, with the checked rational radius inequality"| Z
  Z -->|"head injectivity and tail diagonals"| F
  F -->|"termwise differentiation, evaluation"| S
  S -->|"locally Lipschitz field: uniqueness"| U
```

## The radii-polynomial theorem

The central statement is `RadiiPolynomial.general_radii_polynomial_theorem` in [`RadiiPolynomial/Core/Theorem.lean`](RadiiPolynomial/Core/Theorem.lean) (importing only Mathlib and [`Core/FixedPoint.lean`](RadiiPolynomial/Core/FixedPoint.lean)). Let $E$ be a real Banach space, $V$ a real normed space, $f : E \to V$ differentiable, $\bar x \in E$, $r_0 > 0$, $A : V \to E$ bounded linear injective, and $A^\dagger : E \to V$ bounded linear. Assume (Y) $\lVert Af(\bar x)\rVert \le Y_0$, (Z0) $\lVert I - AA^\dagger\rVert \le Z_0$, (Z1) $\lVert A(A^\dagger - Df(\bar x))\rVert \le Z_1$, (Z2) $\lVert A(Df(c) - Df(\bar x))\rVert \le Z_2(r_0)\,r_0$ on $\bar B_{r_0}(\bar x)$, and (P) the radii polynomial $p(r) = Z_2(r)\,r^2 - (1 - Z_0 - Z_1)\,r + Y_0$ satisfies $p(r_0) < 0$. Then exactly one $\tilde x \in \bar B_{r_0}(\bar x)$ satisfies $f(\tilde x) = 0$.

This follows from a local form in the same file using derivative data on the closed ball only; [`RadiiPolynomial/Core`](RadiiPolynomial/Core) also provides local quadratic and monomial forms and a [box theorem](RadiiPolynomial/Core/Box.lean) (`RadiiPolynomial.box_fixedPoint_of_mapsTo`) with one radius per component.

## Sequence spaces and operators

For problems in sequence spaces, the coefficient algebra is kept apart from the space that contains the zero. Weighted $\ell^1$ with convolution is a Banach algebra when the weight $\omega$ is submultiplicative, while the zero may lie in a space built from weighted $\ell^p$ spaces, which need not be an algebra. Weighted $\ell^1$ with weight $v$ acts by convolution on weighted $\ell^p$ with weight $w$ when $w_{j+l} \le C\,v_l\,w_j$, as in the weighted-$\ell^2$ Duffing certificates.

A bounded linear map out of the weighted $\ell^1$ algebra is given by its values on the atoms $e_m$ (one at index $m$, zero elsewhere): values $v_m$ in a Banach space with $\lVert v_m\rVert \le C\,\omega_m$ define a unique such map (`lpOneAlg.liftCLM`), and in a Banach algebra a weight-bounded family preserving unit and products gives an algebra homomorphism (`lpOneAlg.liftAlgHom`). Taylor evaluation ($e_n \mapsto t^n$, $\lvert t\rvert \le \nu$ in the Taylor weight $\nu^n$) and Fourier evaluation ($e_k \mapsto e^{ik\theta}$ on the unit circle in the Fourier weight $\nu^{\lvert k\rvert}$ with $\nu \ge 1$) arise from this lift, so the weight is chosen for convergence and kept as a parameter in the family theorems. For polynomial equations, one computable syntax (`CompPoly`) expresses both the vector field and the coefficient nonlinearity. The general statements were written for the certified problems, and each should assume only what its proof needs.

## What the examples prove

A zero may be a real root of $x^2 = 2$ unique in a ball, as in [Example 2.4.5](RadiiPolynomial/Examples/FiniteDimensional/Example245). For initial-value problems of ordinary differential equations, the conclusion is an analytic solution equal to every solution with the same initial value on the interval, by Taylor series as above or [Chebyshev series](RadiiPolynomial/Examples/IVP/Chebyshev/Example1421). Quadratic [Duffing](RadiiPolynomial/Examples/Fourier/Duffing) and [Riccati](RadiiPolynomial/Examples/Fourier/Riccati) give real-analytic periodic solutions with coefficients unique in a ball; another gives an [eigenvalue](RadiiPolynomial/Examples/Fourier/Duffing/Polynomial/Eigenpair) and real-analytic periodic eigenfunction. The [Lorenz-84 model](RadiiPolynomial/Examples/FiniteDimensional/Lorenz84) proves one smooth curve of equilibria over a parameter interval.

Some examples check a published approximation: Costin and Tanveer's printed polynomial (arXiv:1303.1416v1) for the [Blasius equation](RadiiPolynomial/Examples/IVP/Chebyshev/Blasius) is within $4\cdot10^{-6}$ on $[0, 5/2]$ of every solution of $F''' + FF'' = 0$, $F(0) = F'(0) = 0$, $F''(0) = 1$; the half line is not treated. Breden's printed center approximates a [square root in polynomial chaos](RadiiPolynomial/Examples/PolynomialChaos/SquareRoot) with Legendre coefficient error at most $0.074$.

For the renormalization operator of Lorenz maps printed by Björn Winckler (arXiv:0908.0723v2, page 10, critical exponent 2), [Lorenz renormalization](RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization) uses series substitution to certify $\lambda \in (0, 1)$ and two power series in its coordinates that satisfy its two fixed-point identities exactly on the printed intervals. Their coefficients are absolutely summable and lie within $1/10000$ in $\ell^1$ of twenty chosen decimals; hyperbolicity, uniqueness, and the paper's class of Lorenz maps are not treated.

For the Benjamin–Bona–Mahony equation, a partial differential equation, the [conclusions](RadiiPolynomial/Examples/BBM) concern coefficients and time slices. For Fourier coefficients of $h_t = \Delta e^{-\Delta h}$ on the two-dimensional torus, [epitaxial growth](RadiiPolynomial/Examples/Fourier/EpitaxialGrowth) integrates each mode in time to prove that every $\alpha \in (0, 1)$ and mean-zero data with $\sum_k \lvert k\rvert^2 \lvert h_{0,k}\rvert \le (1-\alpha)/(2(2-\alpha))$ have a solution for all $t \ge 0$ with $\sum_k \lvert k\rvert^2 \sup_{t \ge 0} e^{\alpha t\lvert k\rvert} \lvert h_k(t)\rvert$ finite. This is the existence sentence of Theorem 1 of David M. Ambrose (arXiv:1807.01740v1, page 8) in dimension 2; uniqueness, the radius of analyticity, and other dimensions are not treated. The guide gives the [final statements of these examples and others](docs/library-guide.md#what-else-the-library-holds-and-what-the-examples-prove).

## Build and check

From the package root, `lake build` builds the library and essential examples (`import RadiiPolynomial` for the library; `import RadiiPolynomial.Examples` adds the essential examples). Five data-backed literature examples build via `lake build RadiiPolynomial.Examples.Literature`. Each [reader package](verification/comparator/) pairs a claim with its numerical inputs and Lean proof.

`decide +kernel` checks a finite inequality in the kernel; `native_decide` uses compiled evaluation and enters as its own axiom (requiring trust in the compiler). `#print axioms` lists the native checks a theorem uses.

## Where next

[Building a product from a recurrence](docs/recurrence.md) starts with one generator
row. The [square equation](verification/comparator/CertificationRoutes/RecurrenceSquare)
shows how the same modes admit a solution in two norms while only the stronger
norm admits the specified correction. The [positive square root](verification/comparator/CertificationRoutes/UltrasphericalRoot)
keeps the weight fixed and changes the basis. Normalized second-kind coefficients
give an expansion on the whole interval where powers with that weight cannot.

For a signed expansion with a finite head and an absolute tail budget, see
[Integrating a series](docs/series-observations.md). The
[Chebyshev load example](verification/comparator/CertificationRoutes/ChebyshevLoad)
proves an optimal interval for the ordinary integral, including the two tails that
attain its endpoints. A separate weighted budget shows how keeping the weights
can halve the radius compared with discarding them first. The same guide covers changes of representation from Legendre
series and the correction required by a missing Fourier mode.

To certify a problem of your own, start with the [new-problem guide](docs/new-problem.md): it goes from the equation to the finite data, the inequalities to check, and the return to the original problem. The [library guide](docs/library-guide.md) gives theorem names, families, and proof details; [`ARCHITECTURE.md`](ARCHITECTURE.md) records module layers and import rules.

## How to cite

The mathematical framework and the design of this library are described in the paper

> Fengyang Wang, Konstantin Mischaikow and Marcio Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*, [arXiv:2610.02335](https://arxiv.org/abs/2610.02335) [math.DS], 2026.

If you use the library, its examples or its design in your own work, please cite this paper. The current version of the paper (3 November 2026) describes the library as it was then; the Git history gives the date of each later addition. The same entry is in [`CITATION.cff`](CITATION.cff), which GitHub shows under "Cite this repository".

Releases of the library are archived on Zenodo with the DOI [10.5281/zenodo.25886797](https://doi.org/10.5281/zenodo.25886797), which resolves to the latest release.

```bibtex
@misc{WangMischaikowGameiro2026,
  author        = {Wang, Fengyang and Mischaikow, Konstantin and Gameiro, Marcio},
  title         = {A {L}ean 4 Framework for the Radii Polynomial Method},
  year          = {2026},
  eprint        = {2610.02335},
  archivePrefix = {arXiv},
  primaryClass  = {math.DS},
  doi           = {10.48550/arXiv.2610.02335},
  url           = {https://arxiv.org/abs/2610.02335}
}
```
