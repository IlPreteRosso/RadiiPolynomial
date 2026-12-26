# RadiiPolynomial

RadiiPolynomial is a Lean library for certifying zeros in Banach spaces by the radii-polynomial method. From an approximate zero and finitely many checked inequalities it proves that a ball of explicit radius contains exactly one zero. In the [central theorem](#the-radii-polynomial-theorem) the bounds are combined in one polynomial $p$, the radii polynomial, and the decisive inequality is $p(r_0) < 0$ at one radius $r_0$. For initial-value and Fourier problems, realization theorems identify the functions represented by the certified coefficients.

The certificates follow one route: finite numerical data, proved bounds, exactly one zero of a map on a Banach space and, where it is proved, a solution of the original problem represented by that zero. An example supplies its equation, a space (for sequences, with a weight), an approximate zero, and inequalities that a computer decides. The steps between them are proved in the library for a family of problems: a rational check implies a real bound; if $F$ is the map whose zero is sought and $A$ an injective approximate inverse of its derivative, a zero of $A \circ F$ is a zero of $F$; and, where a realization theorem is proved, the coefficients found are those of a function that solves the equation.

For problems in sequence spaces, the coefficient algebra is kept apart from the space that contains the zero. Weighted $\ell^1$ with convolution is a Banach algebra when the weight is submultiplicative. The zero may lie in a space built from weighted $\ell^p$ spaces, which need not be an algebra: weighted $\ell^1$ with weight $v$ acts by convolution on weighted $\ell^p$ with weight $w$ when $w_{j+l} \le C\,v_l\,w_j$. The Duffing certificates find their zeros in weighted $\ell^2$. A bounded linear map out of the algebra is given by its values on the atoms $e_m$ (one at index $m$, zero elsewhere): values $v_m$ in a Banach space with $\|v_m\| \le C\omega_m$, where $\omega$ is the weight, define exactly one such map. Evaluation of a Taylor series, $e_n \mapsto t^n$, is such a map for the weight $\nu^n$ and $|t| \le \nu$, so the weight is chosen for convergence, and the family theorems keep it as a parameter. The general statements were written for the certified problems, and each should assume only what its proof needs.

## One problem from start to end

What does Lean prove about $\dot x = x^2 - x$, $x(0) = \tfrac12$, solved by a Taylor series about $t = 0$? This is [Example 8.1](RadiiPolynomial/Examples/IVP/Taylor/Example81/). In $\ell^1_\nu(\mathbb N)$ with $\|a\| = \sum_n |a_n|\,\nu^n$ and $\nu = 1$, let

$$
F(a)_0 = a_0 - \tfrac12,\qquad F(a)_{n+1} = (n+1)\,a_{n+1} - (a*a - a)_n,\qquad G = A \circ F,
$$

with $*$ the Cauchy product and $A$ the example's approximate inverse. The first theorem, [`Example81.Cert.main_theorem`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Certificate.lean), concerns coefficients: exactly one $\tilde x$ in the closed ball of radius $1/10$ about the approximate zero $\bar a$ satisfies $G(\tilde x) = 0$.

The second, [`Example81.Cert.analytic_existsUnique`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Analytic.lean), concerns the differential equation. There is $u$ with $u(0) = \tfrac12$, $u' = u^2 - u$ and $|u(t)| \le R$ for every $t \in (-1, 1)$, where $R = \|\bar a\| + \tfrac1{10}$; every $v$ with $v(0) = \tfrac12$ and $v' = v^2 - v$ on $(-1, 1)$ equals $u$ there; no bound on $v$ is assumed. The series $\sum_n\tilde x_n t^n$ supplies such a solution (`Example81.Cert.x_analytic_isBallSolution`) and is [real analytic on the interval](RadiiPolynomial/Examples/IVP/Taylor/Example81/Analyticity.lean) (`Example81.Cert.logistic_analyticOnNhd`).

The example chooses the initial value $\tfrac12$, the approximate zero $\bar a$, the coefficient radius $1/10$ and the weight $\nu = 1$. The interval $(-\nu, \nu)$ comes from the weight, and the existence theorem accepts as bound on $|u|$ every $R$ with $\|\tilde x\| \le R$, here $\|\bar a\| + \tfrac1{10}$.

```mermaid
flowchart TD
  C["finite inequalities between rationals<br/>(5 by decide +kernel, 1 by native_decide)"]
  B["the four bounds Y₀, Z₀, Z₁, Z₂ on G"]
  Z["coefficient zero: one x̃ with G(x̃) = 0 in the ball"]
  F["F(x̃) = 0"]
  S["u(t) = Σ x̃ₙ tⁿ solves the problem on (−1, 1)"]
  U["every solution with the same initial value equals u on (−1, 1)"]
  C -->|"soundness: a rational check implies the real bound"| B
  B -->|"radii-polynomial theorem, with the checked rational radius inequality"| Z
  Z -->|"finite-block injectivity and nonzero tail diagonals recover the raw equations"| F
  F -->|"termwise differentiation and polynomial evaluation give the IVP"| S
  S -->|"a polynomial field is Lipschitz near every point: ODE uniqueness"| U
```

## The radii-polynomial theorem

The central statement is `RadiiPolynomial.general_radii_polynomial_theorem` in [`RadiiPolynomial/Core/Theorem.lean`](RadiiPolynomial/Core/Theorem.lean), which imports only Mathlib and [`Core/FixedPoint.lean`](RadiiPolynomial/Core/FixedPoint.lean). Let $E$ be a real Banach space, $V$ a real normed space, $f : E \to V$ differentiable, $\bar x \in E$ and $r_0 > 0$. Let $A : V \to E$ be bounded, linear and injective, and $A^\dagger : E \to V$ bounded and linear. Assume (Y) $\|Af(\bar x)\| \le Y_0$, (Z0) $\|I - AA^\dagger\| \le Z_0$, (Z1) $\|A(A^\dagger - Df(\bar x))\| \le Z_1$, (Z2) $\|A(Df(c) - Df(\bar x))\| \le Z_2(r_0)\,r_0$ for every $c \in \bar B_{r_0}(\bar x)$, and (P) the radii polynomial $p(r) = Z_2(r)\,r^2 - (1 - Z_0 - Z_1)\,r + Y_0$ satisfies $p(r_0) < 0$. Then exactly one $\tilde x \in \bar B_{r_0}(\bar x)$ satisfies $f(\tilde x) = 0$.

It is a corollary of a local form in the same file, which uses derivative data on the closed ball only. For several unknowns of different kinds, a [box theorem](RadiiPolynomial/Core/Box.lean) gives each component its own radius.

## What the examples prove

The zero may be a real number: [Example 2.4.5](RadiiPolynomial/Examples/FiniteDimensional/Example245) finds exactly one $x$ with $x^2 = 2$ and $\lvert x - 13/10\rvert \le 3/20$. For an initial value problem the conclusion is an analytic solution that equals every other solution with the same initial value on the stated interval, by a Taylor series as above or by a [Chebyshev series](RadiiPolynomial/Examples/IVP/Chebyshev/Example1421). The quadratic [Duffing](RadiiPolynomial/Examples/Fourier/Duffing) and [Riccati](RadiiPolynomial/Examples/Fourier/Riccati) examples prove the existence of real-analytic periodic solutions whose Fourier coefficients are unique in a ball; a related example proves an [eigenvalue](RadiiPolynomial/Examples/Fourier/Duffing/Polynomial/Eigenpair) with a real-analytic periodic eigenfunction. For the [Lorenz-84 model](RadiiPolynomial/Examples/FiniteDimensional/Lorenz84) the conclusion is one smooth curve of equilibria over a parameter interval.

Some examples check a published approximation against the solution. The polynomial printed by Costin and Tanveer (arXiv:1303.1416v1) for the [Blasius equation](RadiiPolynomial/Examples/IVP/Chebyshev/Blasius) is within $4\cdot10^{-6}$ on $[0, 5/2]$ of every solution of $F''' + FF'' = 0$, $F(0) = F'(0) = 0$, $F''(0) = 1$, and Breden's printed center approximates a [square root in polynomial chaos](RadiiPolynomial/Examples/PolynomialChaos/SquareRoot) with Legendre coefficient error at most $0.074$. For the Benjamin–Bona–Mahony equation, a partial differential equation, the [conclusions](RadiiPolynomial/Examples/BBM) concern the coefficients and their time slices. The guide gives the [final statements of these examples and others](docs/library-guide.md#what-else-the-library-holds-and-what-the-examples-prove).

## Build and check

From the package root, `lake build` builds the public library and the essential examples. `import RadiiPolynomial` imports the library only; `import RadiiPolynomial.Examples` adds the essential examples. Five data-backed literature examples build separately with `lake build RadiiPolynomial.Examples.Literature`. Each [reader package](verification/comparator/) identifies a mathematical claim, its numerical inputs and the Lean proof.

A finite check can be decided by evaluation. `decide +kernel` evaluates it in the kernel; `native_decide` uses compiled evaluation and enters the proof as its own axiom, so accepting it means trusting the compiler for that check. `#print axioms` shows which native checks a particular theorem depends on.

## Where next

To certify a problem of your own, start with the [new-problem guide](docs/new-problem.md): it goes from the equation to the finite data, the inequalities to check and the return to the original problem. The [library guide](docs/library-guide.md) gives theorem names, the families and proof details. [`ARCHITECTURE.md`](ARCHITECTURE.md) records where each module belongs and what it may import.
