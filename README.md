# RadiiPolynomial

RadiiPolynomial is a Lean library for certifying zeros in Banach spaces. For initial-value and Fourier problems, realization theorems identify the functions represented by the certified coefficients. The [library guide](docs/library-guide.md) gives theorem names and proof details.

## 1. A worked problem: Example 8.1

**The question.** What does Lean prove about $\dot x = x^2 - x$, $x(0) = \tfrac12$, solved by a Taylor series about $t = 0$ (folder [`RadiiPolynomial/Examples/IVP/Taylor/Example81/`](RadiiPolynomial/Examples/IVP/Taylor/Example81/)), and where does each number come from?

**A coefficient zero.** [`Example81.Cert.main_theorem`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Certificate.lean). In $\ell^1_\nu(\mathbb N)$ with $\|a\| = \sum_n |a_n|\,\nu^n$ and $\nu = 1$, let

$$
F(a)_0 = a_0 - \tfrac12,\qquad F(a)_{n+1} = (n+1)\,a_{n+1} - (a*a - a)_n,\qquad G = A \circ F,
$$

with $*$ the Cauchy product and $A$ the example's approximate inverse. Exactly one $\tilde x$ in the closed ball of radius $1/10$ about the center $\bar a$ satisfies $G(\tilde x) = 0$.

**An IVP solution.** [`Example81.Cert.analytic_existsUnique`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Analytic.lean). There is $u$ with $u(0) = \tfrac12$, $u' = u^2 - u$ and $|u(t)| \le R$ for every $t \in (-1, 1)$, where $R = \|\bar a\| + \tfrac1{10}$; every $v$ with $v(0) = \tfrac12$ and $v' = v^2 - v$ on $(-1, 1)$ equals $u$ there; no bound on $v$ is assumed. The series $\sum_n\tilde x_n t^n$ supplies such a solution (`Example81.Cert.x_analytic_isBallSolution`) and is [real analytic on the interval](RadiiPolynomial/Examples/IVP/Taylor/Example81/Analyticity.lean) (`Example81.Cert.logistic_analyticOnNhd`).

| Where it comes from | Value | Source |
|---|---|---|
| Initial condition | `x₀` $= 1/2$ at $t = 0$, with the equation `f_cpoly`, the syntax of $x^2 - x$ | the example, [`Algebra.lean`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Algebra.lean) |
| Coefficient radius | `r_minus` $= 1/10$ | the example, [`Numbers.lean`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Numbers.lean) |
| Weight | `ν_val` $= 1$ | the example, [`Algebra.lean`](RadiiPolynomial/Examples/IVP/Taylor/Example81/Algebra.lean) |
| Interval $(-1, 1)$ | the library's solution class `IVP.IsBallSolution` turns the weight into $(-\nu, \nu)$ | the library |
| Trajectory radius $R = \lVert\bar a\rVert + r_0$ | fixed by the family theorem; the example only names it `R_traj` | the library |

```mermaid
flowchart TD
  C["finite inequalities between rationals<br/>(5 by decide +kernel, 1 by native_decide)"]
  B["the four bounds Y₀, Z₀, Z₁, Z₂ on G"]
  Z["coefficient zero: one x̃ with G(x̃) = 0 in the ball"]
  F["F(x̃) = 0"]
  S["u(t) = Σ x̃ₙ tⁿ solves the problem on (−1, 1)"]
  U["every solution with the same initial value equals u on (−1, 1)"]
  C -->|"1. soundness: a rational check implies the real bound"| B
  B -->|"2. radii-polynomial theorem of §2, with the checked rational radius inequality"| Z
  Z -->|"3. finite-block injectivity and nonzero tail diagonals recover the raw equations"| F
  F -->|"4. termwise differentiation and polynomial evaluation give the IVP"| S
  S -->|"5. a polynomial field is Lipschitz near every point: ODE uniqueness"| U
```

**Start another problem.** The [new-problem guide](docs/new-problem.md) separates the equation, finite description, validation and physical return. For Taylor IVPs, `IVP.HeadData` supplies the common finite input and `IVP.TaylorCertQ` checks the selected return; the witness's raw rows feed the physical theorem. The analogous Chebyshev route has a different tail and physical interpretation. The [library guide](docs/library-guide.md) explains the evidence required at each step.

Taylor and Chebyshev have function-level uniqueness theorems. The quadratic Duffing and the Riccati examples realize periodic solutions and prove uniqueness in coefficient balls; the cubic Duffing example proves uniqueness of a coefficient zero. The [guide](docs/library-guide.md) gives the precise solution classes.

## 2. The radii-polynomial theorem

`RadiiPolynomial.general_radii_polynomial_theorem` in [`RadiiPolynomial/Core/Theorem.lean`](RadiiPolynomial/Core/Theorem.lean), a module that imports Mathlib only, is a corollary of a local form in the same file. Let $E$ be a real Banach space, $V$ a real normed space, $f : E \to V$ differentiable, $\bar x \in E$ and $r_0 > 0$. Let $A : V \to E$ be bounded, linear and injective, and $A^\dagger : E \to V$ bounded and linear. Assume (Y) $\|Af(\bar x)\| \le Y_0$, (Z0) $\|I - AA^\dagger\| \le Z_0$, (Z1) $\|A(A^\dagger - Df(\bar x))\| \le Z_1$, (Z2) $\|A(Df(c) - Df(\bar x))\| \le Z_2(r_0)\,r_0$ for every $c \in \bar B_{r_0}(\bar x)$, and (P) $p(r_0) = Z_2(r_0)\,r_0^2 - (1 - Z_0 - Z_1)\,r_0 + Y_0 < 0$. Then exactly one $\tilde x \in \bar B_{r_0}(\bar x)$ satisfies $f(\tilde x) = 0$.

For the IVPs the zero theorem uses the identity as its operator on the preconditioned map $G$. A separate injectivity argument recovers the original coefficient equations from $G(\tilde x) = 0$. The power-series family applies the theorem to its own map $x \mapsto P(x) - b$, with its real approximate inverse as operator, whose raw-zero detector is established by its checked finite head and nonzero tail symbol (`SeriesPolynomialTest.existsUnique`). The quadratic Fourier families on weighted $\ell^2$ and the BBM family (`BBM.existsUnique_zero_residual`) use the quadratic local forms in [`RadiiPolynomial/Core/Quadratic.lean`](RadiiPolynomial/Core/Quadratic.lean). The Fourier family whose nonlinearity is one monomial $a^{\star d}$ of positive degree $d$ uses the monomial local form `monomial_radii_theorem_local` in [`RadiiPolynomial/Core/Monomial.lean`](RadiiPolynomial/Core/Monomial.lean).

For several unknowns of different kinds the library also has a box theorem: on a finite product of Banach spaces with one radius per component, `RadiiPolynomial.box_fixedPoint_of_mapsTo` in [`RadiiPolynomial/Core/Box.lean`](RadiiPolynomial/Core/Box.lean) gives exactly one fixed point in the box from its invariance and a matrix of bounds $K$ of the derivative blocks with $K\eta < \eta$ for a positive weight $\eta$. [`RadiiPolynomial/Core/BlockPolynomial.lean`](RadiiPolynomial/Core/BlockPolynomial.lean) reads $K$ and the invariance off a polynomial map written as a sum of multilinear terms with one slot per argument (`box_zero_of_blockPoly`, `box_zero_of_blockPoly_remainder`); the terms need no algebra structure and no symmetry.

## 3. What else the library holds

**Coefficient lifts.** A family with $\|v_m\|\le C\omega_m$ in a Banach space defines the unique bounded linear map from weighted $\ell^1$ taking the atom $e_m$ to $v_m$ (`lpOneAlg.liftCLM`). If the target is a Banach algebra and the family satisfies the unit and product laws, the lift is an algebra homomorphism (`lpOneAlg.liftAlgHom`). With scalars in a complete normed field and a positive submultiplicative weight on a commutative additive monoid, `lpOneAlg.weightedCharEquiv` identifies scalar algebra homomorphisms with weight-bounded characters. Taylor and Fourier evaluation send $e_n$ to $t^n$ and $e_k$ to $e^{ik\theta}$, respectively, for $|t|\le\nu$ in the Taylor weight $\nu^n$ and on the unit circle for Fourier weight $\nu^{|k|}$ with $\nu\ge1$.

**Where the zero lives.** For Taylor in $L$ copies of $\ell^1_{\nu^n}(\mathbb N)$ (`XL1 ν L`), and for Chebyshev in $L$ copies of $\ell^1_{\nu^{|k|}}(\mathbb Z)$ (`XCheb ν L`). The Duffing certificates locate zeros in weighted $\ell^2$ with the weights $\nu^{|n|}$ (`X₂ ℂ ν`), $(1+|n|)^2$ and $(6/5)^{|n|}(1+|n|)^2$; the quadratic Fourier family behind them holds for every positive weight $m$ with $m(j+l) \le m(j)\,m(l)$. The cubic Duffing certificate locates its zero in $\ell^2$ with the weight $(6/5)^{|n|}$. The Fourier family of degree $d$ behind it holds for every such weight with finite fibre sums $S_d(n) = \sum_{k_1+\dots+k_d = n} \big(m_n / \prod_i m_{k_i}\big)^2$ and a bound on $\sqrt{S_d(n)}/|\mu_n|$ off the head. Each raw convolution coefficient $(a^{\star d})_n$ is then absolutely convergent. Applying the head matrix and the tail multiplier gives a bounded $d$-linear map into that space, and the space needs no product. Weighted $\ell^1$ acts on that space by convolution. On a weighted $\ell^p$ space, $p \ne \infty$, over a commutative index, whose weight has ratio rows $m_n/(m_a m_b)$ bounded by $K$ at the conjugate exponent, `Fourier.PolynomialFace.existsUnique_rawF` in [`RadiiPolynomial/Applications/Fourier/PolynomialFace.lean`](RadiiPolynomial/Applications/Fourier/PolynomialFace.lean) gives exactly one zero of the raw map $\mu_n a_n - P(a)_n - g_n$ for one unknown and any polynomial nonlinearity $P$ written in `CompPoly`, with a finite head and a diagonal tail; its curvature premise is read off the syntax of $P$ in the physical norm. The polynomial-weight Duffing zero is certified this way as well (`FourierDuffing.Polynomial.Face.existsUnique_raw_polyFace`, with the statement of `FourierDuffing.Polynomial.Certificate.existsUnique_raw`). The exponential Fourier example, by contrast, finds its zero in complex $\ell^1$. The zero of Example 2.4.5 is a real number. The BBM coefficients have a Fourier index for space and a Taylor or Chebyshev index for time.

**Product carrier and affine transport.** On a [product index](RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/ProductCarrier.lean), the weight is $u_m v_n$. A weight-bounded family on the second index gives a bounded linear evaluation into the first factor (`lpOneAlg.evalSnd`). [Affine substitution](RadiiPolynomial/Analysis/SequenceSpace/CrossGeometry/Affine.lean) changes Taylor time to Chebyshev time and intertwines their integration operators. The BBM example uses it to transport a coefficient zero.

**The BBM family.** For the periodic Benjamin–Bona–Mahony equation $u_t+u_x+uu_x-u_{xxt}=0$ with initial data $\cos x$, Fourier expansion in space and integration in time lead to $a=b+K(a+\tfrac12 a^2)$. The [BBM certificate](RadiiPolynomial/Applications/BBM/) proves existence and uniqueness in a ball of Taylor coefficients. The Chebyshev result transports that zero. The formal conclusions concern coefficients and their time slices.

**Polynomial interpretation.** One syntax `CompPoly` gives both the vector field and the coefficient nonlinearity; evaluation commutes with it (`MvPolyBridge.eval_evalBanach`, in [`RadiiPolynomial/Algebra/`](RadiiPolynomial/Algebra/)). The norm and Lipschitz constants read off the syntax also hold in an algebra whose unit has norm at most $u$ (`MvPolyBridge.CompPoly.normBoundU`, `MvPolyBridge.CompPoly.lipschitzBoundU`). On finitely supported coefficient data the syntax is evaluated exactly, with its value in the monoid algebra (`MvPolyBridge.CompPoly.evalFin`, `MvPolyBridge.CompPoly.toAddMonoidAlgebra_evalFin`); the rational leaf of the cubic Duffing certificate computes the powers of its candidate and the symbol of its derivative this way, over the Gaussian rationals.

**Operator estimates.** Finite-plus-tail block-diagonal operators on $(\ell^1_\nu)^L$ live in [`RadiiPolynomial/Operators/`](RadiiPolynomial/Operators/) (`SystemBlockDiagData.norm_toCLM_le`: operator norm at most finite block norm plus tail bound). Operators on weighted $\ell^p$ live in [`RadiiPolynomial/Analysis/SequenceSpace/WeightedLp/Operators/`](RadiiPolynomial/Analysis/SequenceSpace/WeightedLp/Operators/) (`WeightedLp.blockMap`, `WeightedLp.norm_diagCLM_le`). Multiplication operators are `lpOneAlg.mulLeftCLM` and `WeightedLp.convCLM`. The weighted $\ell^p$ space itself carries no ring structure; a copy of it with the norm $K\lVert\cdot\rVert$, `WeightedLp.ConvolutionAlgebra`, is a normed ring for $p \ne \infty$ whose unit has norm $K m_0$, in general different from $1$.

**Rational-to-real soundness.** [`RadiiPolynomial/Certification/`](RadiiPolynomial/Certification/) proves that rational checks imply the real bounds, for example the checked `IVP.TaylorCertQ` plan or `FinitePolynomial.Validation` for interval inputs.

Taylor and Chebyshev share the coefficient algebra, polynomial syntax and finite-plus-tail block estimates. The [guide](docs/library-guide.md) identifies the family theorems and the operators each expansion uses.

## 4. Verification

The examples verify finite numerical conditions, and soundness theorems convert them into analytic bounds. `decide +kernel` evaluates a decision in the kernel. `native_decide` uses compiled evaluation; `#print axioms` shows which native checks a particular theorem depends on. Each such check enters the proof as its own axiom, so accepting it means trusting the compiler for that check. Example 8.1 checks $Y_0$ by `native_decide`; Example 14.2.1 uses kernel evaluation for its finite certificate checks.

From the package root, `lake build` builds the public library and the essential examples through the default `RadiiPolynomialExamples` target. `import RadiiPolynomial` imports the public library only; `import RadiiPolynomial.Examples` adds the essential examples. Build the five data-backed literature examples separately with `lake build RadiiPolynomial.Examples.Literature`. Each [reader package](verification/comparator/) identifies the mathematical claim, its numerical inputs, and the Lean proof.

## 5. Examples with a different kind of output

| Example (under [`RadiiPolynomial/Examples/`](RadiiPolynomial/Examples/)) | Final statement |
|---|---|
| [`PolynomialChaos/SquareRoot`](RadiiPolynomial/Examples/PolynomialChaos/SquareRoot) | Using Breden's printed center and approximate inverse, `ChaosSquareRoot.Legendre.proposition_2_16` certifies the positive square root with real Legendre coefficient error at most $0.074$. The even Laurent presentation gives physical pointwise and mean bounds. The [reader package](verification/comparator/PolynomialChaos/SquareRoot/README.md) identifies all three targets. |
| [`FiniteDimensional/Example245`](RadiiPolynomial/Examples/FiniteDimensional/Example245) | `Example245.Cert.sqrt2`: exactly one $x$ with $x^2 = 2$ and $\lvert x - 13/10\rvert \le 3/20$ |
| [`FiniteDimensional/Lorenz84`](RadiiPolynomial/Examples/FiniteDimensional/Lorenz84) | `RadiiPolynomial.Examples.FiniteDimensional.Lorenz84.lorenz84_branch`: one smooth curve of equilibria of the Lorenz-84 model over $[0.8, 0.925]$. At each parameter it is the only equilibrium within $0.007$, $0.0042$ or $0.0039$ (one radius for each of three segments) of the point of a polygon through four approximate equilibria. The [reader package](verification/comparator/FiniteDimensional/Lorenz84/README.md) states the claim. |
| [`PowerSeries/Example77`](RadiiPolynomial/Examples/PowerSeries/Example77) | Positive square-root branch (`Example77.Cert.x_analytic_sqrt`), with interior analyticity (`analyticOnNhd_x_analytic`) and $u(t)^2 = \lambda_0 + t$ for $\lvert t\rvert \le \nu$ |
| [`IVP/Chebyshev/Blasius`](RadiiPolynomial/Examples/IVP/Chebyshev/Blasius) | `RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.blasius_approximation`: a solution of $F''' + FF'' = 0$, $F(0) = F'(0) = 0$, $F''(0) = 1$ exists on $[0, 5/2]$, and the polynomial printed by Costin and Tanveer (arXiv:1303.1416v1) approximates $F$, $F'$, $F''$ within $4\cdot10^{-6}$, $4.5\cdot10^{-6}$, $3.5\cdot10^{-6}$. `blasius_every_solution` gives the same bounds for every solution on this interval. The half line is not treated. The [reader package](verification/comparator/IVP/Blasius/README.md) states both claims. |
| [`Fourier/Duffing`](RadiiPolynomial/Examples/Fourier/Duffing) | `FourierDuffing.Certificate.duffing_analytic_solution`: a real-analytic $2\pi$-periodic solution of $u'' + u'/10 + 4u - u^2 = \cos t$, holomorphic on $\lvert\operatorname{Im} z\rvert < \log(6/5)$ |
| [`Fourier/Duffing/Cubic`](RadiiPolynomial/Examples/Fourier/Duffing/Cubic) | `FourierDuffing.Cubic.Certificate.duffing_cubic_l2_existsUnique`: exactly one zero of the Fourier coefficient map of $u'' + u'/10 + 4u - u^3 = \cos t$ in the closed ball of radius $1/250000$ about the center in $\ell^2$ with weight $(6/5)^{\lvert n\rvert}$ |
| [`Fourier/Duffing/Combined`](RadiiPolynomial/Examples/Fourier/Duffing/Combined) | `FourierDuffing.Combined.Enclosure.certified_closed_strip_error`: the combined-weight Duffing estimate bounds the reconstruction error on a whole closed complex strip |
| [`Fourier/Duffing/Polynomial/Eigenpair`](RadiiPolynomial/Examples/Fourier/Duffing/Polynomial/Eigenpair) | `FourierDuffing.Polynomial.Eigenpair.duffing_eigenfunction_analytic`: an eigenvalue $\lambda > 4$ with a real-analytic periodic eigenfunction |
| [`Fourier/Duffing/Polynomial/Eigenpair`](RadiiPolynomial/Examples/Fourier/Duffing/Polynomial/Eigenpair) | `FourierDuffing.Polynomial.Eigenpair.duffing_eigenpair_box` and `FourierDuffing.Polynomial.Eigenpair.duffing_eigenpair_box_remainder`: exactly one eigenpair $(v, \lambda)$ with $\langle v, v\rangle = 1$ in the box $\lVert v - \bar v\rVert \le 1/30$, $\lvert\lambda - \bar\lambda\rvert \le 13/100$, and in the box $\lVert v - \bar v\rVert \le 1/30$, $\lvert\lambda - \bar\lambda\rvert \le 1/5$; the one-radius inequality of the same bounds fails at every radius $r \ge 13/100$ |
| [`Fourier/Riccati`](RadiiPolynomial/Examples/Fourier/Riccati) | `FourierRiccati.coefficient_error`: $\lvert a_n - \bar a_n\rvert \le \tfrac1{100}\,\nu^{-\lvert n\rvert}$ |
| [`Galerkin/Fisher`](RadiiPolynomial/Examples/Galerkin/Fisher.lean) | `ExampleFisher.norm_A_fderiv_fisherGalerkin_sub_le`: a $Z_2$ bound alone |
| [`BBM/TaylorSource`](RadiiPolynomial/Examples/BBM/TaylorSource.lean) | `BBMDilation.existsUnique_zero_T` certifies exactly one Fourier–Taylor coefficient zero in the closed ball of radius $1/4$ about the initial cosine coefficients, for final time $1/5$. |
| [`BBM/Dilation`](RadiiPolynomial/Examples/BBM/Dilation.lean) | For $\mu\ge1$, $\beta>0$ and $\beta(1+\mu)\le1$, `BBMDilation.dilation_zero` transports that zero to reflection-symmetric Chebyshev coefficients for final time $2\beta/5$. |

Tighter residual estimates locate the same zero inside the larger uniqueness ball. BBM computes the residual norm (radius $1/5$ inside $1/4$), Riccati computes its square ($1/70000$ inside $1/100$), and the Duffing eigenpair bounds the effect of uncertainty in the potential by Schur's test ($1/350$ inside $1/20$).

The same logistic equation is also solved by a Chebyshev series anchored at $u(-1) = \tfrac12$ on $[-1, 1]$ (`Example1421.Cert.analytic_solution_existsUnique_radius_one`). The [library guide](docs/library-guide.md) compares the two expansions row by row.
