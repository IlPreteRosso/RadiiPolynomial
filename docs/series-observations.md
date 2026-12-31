# Integrating a series from a finite head and one tail bound

Suppose the first $N$ coefficients are known and the remaining coefficients
can have either sign. How accurately do these data determine an integral?
The relevant quantity is the supremum of the absolute **integrals of omitted modes**.
A mode can have unit sup norm and contribute exactly zero.

## Ordinary Chebyshev coefficients

Import `RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Integral`.
In [RadiiPolynomial.ChebyshevIntegral](../RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/Integral.lean),
the convention is $f(x)=\sum_{n\ge0}a_nT_n(x)$, with one copy of every mode.
For [symmetric Laurent data](../RadiiPolynomial/Analysis/SequenceSpace/Chebyshev/Evaluation.lean)
$c$, use $a_0=c_0$ and $a_n=2c_n$ for $n>0$. Apply the same conversion to the
tail mass. For an integral with a variable upper limit in this symmetric
representation, use [ChebyshevIVP.integral_eval](../RadiiPolynomial/Applications/IVP/Chebyshev/Trajectory.lean).

Let $N$ be the **first omitted index**. Supply
`HasSum (fun n => |a (n + N)|) m` and a bound $m\le M$. The witness $m$
is the actual mass. If only summability and an upper bound on the sum are
available, take the sum itself as witness using `Summable.hasSum`.
A bound on the signed sum alone permits arbitrarily large cancellations.

1. `converges_and_integrable` gives summability at every point of $[-1,1]$
   and interval integrability of the full series. The finite head requires
   no convergence argument.
2. `error_le` bounds the difference between the ordinary integral and the
   signed head sum by $m$ times `tailConstant N`. Use $m\le M$ to replace
   $m$ by the certified budget.
3. `error_le_iff` characterizes all valid uniform constants. A single omitted
   mode attains the least one.

For length measure $dx$, substitution $x=\cos\theta$ gives the familiar
Clenshaw–Curtis moments (Trefethen, *Is Gauss Quadrature Better Than
Clenshaw–Curtis?*, §2). Here the input consists of coefficients directly.

$$
\mu_n=\int_{-1}^1 T_n(x)\,dx=
\begin{cases}2/(1-n^2)& n\text{ even},\\0& n\text{ odd}.\end{cases}
\qquad
\left|\int_{-1}^1 f(x)\,dx-\sum_{n<N}a_n\mu_n\right|
\le M C_N .
$$

For $N=0$, $C_0=2$. Otherwise let $j$ be the first even index at least $N$.
Then $C_N=2/(j^2-1)$. The sign of each retained moment matters.

### A signed load

The [ChebyshevLoad example](../RadiiPolynomial/Examples/CertificationRoutes/ChebyshevLoad.lean)
fixes the five coefficients $(1/2,-1/4,3/4,1/8,-1/2)$ with $M=1/1000$.
The head contributes $1-1/2+1/15=17/30$. Degree five integrates to zero,
and degree six contributes $-2/35$ per unit coefficient. Thus the load lies in

$$
\left[\frac{17}{30}-\frac1{17500},\ \frac{17}{30}+\frac1{17500}\right].
$$

Follow `regularity` and `enclosure` to substitute different head data.
For these synthetic data, `endpoints` takes $a_6=\pm1/1000$ with all other
omitted coefficients zero. Hence `optimal_width` gives $1/8750$ as the least
width for the entire admissible class. Additional equations constraining
the tail could exclude these extremizers.

## Other modes and weights

Import [RadiiPolynomial.Analysis.Calculus.SeriesIntegral](../RadiiPolynomial/Analysis/Calculus/SeriesIntegral.lean).
For continuous real modes bounded by one on the interval and absolutely
summable real coefficients, `RadiiPolynomial.SeriesIntegral.analyze` returns
pointwise summability, interval integrability and a `HasSum` for the integrated
series. `analyze_smul` handles coefficients in a complete real normed space.
For scalar data, `error` applies directly to an existing sum of products.
`price_iff` equates a uniform scalar error bound with the corresponding bound
on every omitted moment. Testing one coefficient at a time proves necessity.

These tail theorems use **unweighted absolute mass**. For a budget
$\sum_{n\ge N}w_n|a_n|\le M$ with $w_n\ge1$, the same unweighted estimate
still applies. The weighted refinement below is a mathematical consequence
that has not been formalized here. Apply the scalar product estimate to
$w_na_n$ and $\mu_n/w_n$ after justifying the sum. The resulting sharp
constant is $\sup_{n\ge N}|\mu_n|/w_n$ by the same single-mode test.
This supremum need not be attained for general modes.

## Changing coordinates before observation

For a multiplicative change of representation, import
[RadiiPolynomial.Analysis.SequenceSpace.Legendre.Realization](../RadiiPolynomial/Analysis/SequenceSpace/Legendre/Realization.lean).
In `RadiiPolynomial.Legendre.Series`, start with the real Gaunt algebra
(`PosWeight`, `GauntWeight`, `WeightFloor`) and a complete real normed algebra
with rational scalars. Choose the image $g$ of `atom 1`. Bonnet's recurrence
forces every image $P_n(g)$. For a prescribed bound $C$, `admits_iff` tests

$$
\forall n,\quad \|P_n(g)\|\le C w_n .
$$

Given this proof, `realize` constructs the unique continuous unital algebra
map with that generator image. Multiplicativity follows by intertwining
generator multiplication and extending by density. The target may be
noncommutative because all columns are polynomials in the same element.
`observe_real` transports evaluation once a continuous real character
sends $g$ to the desired point of $[-1,1]$. Compare Lasser–Perreiter,
Lemma 2.1 and Theorem 2.2, for connection columns between polynomial hypergroups.

**Check all degrees.** At unit weight, $|i|=1$ but $P_2(i)=-2$.
This rules out even a larger finite bound for a continuous character:
the powers of the degree-two atom have norm at most one, while their
proposed images have modulus $2^k$ at power $k$.

For $\nu\ge1$, [RadiiPolynomial.CrossGeometry.legendreToChebyshev](../RadiiPolynomial/Analysis/SequenceSpace/CrossGeometry/Legendre.lean)
uses the half-sum of two inverse Laurent shifts. Their norms are bounded
by $\nu$, so the [recurrence estimate](../RadiiPolynomial/Analysis/SequenceSpace/Legendre/ShiftBound.lean)
gives $\|P_n(g)\|\le\nu^n$. For an admitted Legendre weight $w$, pass
the bound $\nu^n\le w_n$ at each degree. At $w_n=\nu^n$ the map to
the symmetric Chebyshev algebra has norm one. It preserves interval
values. The [Table 1 transfer](../RadiiPolynomial/Examples/PolynomialChaos/SquareRoot/Transfer.lean)
is the only application of this map in the present library. It was added
with the map and uses unit weight. One Legendre certificate
identifies the root in both models and gives its error and uniqueness
in the entire target ball. The independent Laurent proof already supplies
the target bounds and still serves the pointwise and mean estimates.

The separate [uniqueness argument](../RadiiPolynomial/Applications/Algebra/SquareRoot.lean)
uses the inclusion of the target ball in a larger closed ball centered at a scalar.
In any unital real normed algebra, squaring is injective on the closed ball of
radius $r$ about $c$ if $r+\|c-t1\|\le t$. This allows equality. When the unit has norm one, the larger ball then reaches zero.
For $c=t$ in the reals with $t\ge 0$, every larger radius $r>t$ includes
both $r-t$ and its negative. The application has strict slack.

To transport an equation, check its other operations separately.
An approximate inverse, numerical bounds and the class of competitors
for uniqueness each require their own justification.

## Reading a Fourier derivative

In `RadiiPolynomial.Fourier`, choose the theorem by the rows available.

- **All rows.** [`iteratedDeriv_realRealization`](../RadiiPolynomial/Analysis/SequenceSpace/Fourier/Realization.lean)
  takes absolute summability of the differentiated coefficients. An equality
  on every row lets you substitute an absolutely summable forcing directly.
  See [Fourier exponential](../RadiiPolynomial/Examples/Fourier/Exponential/Analytic.lean).
- **Only nonzero rows.** [`hasDerivAt_realRealization_of_nonzero_modes`](../RadiiPolynomial/Analysis/SequenceSpace/Fourier/DerivativeRows.lean)
  takes absolutely summable forcing $b$ and the nonzero first derivative rows.
  It recovers the derivative of the real realization as
  $\operatorname{Re}\sum_n b_n e^{int}-\operatorname{Re} b_0$.
  To recover the full real forcing, prove its mean vanishes.
  See [convective Cahn–Hilliard](../RadiiPolynomial/Examples/Fourier/ConvectiveCahnHilliard/Regularity.lean).

Both statements concern the real part of the series. Identifying a nonlinear
physical field still requires its realization law and the relevant reality
conditions, such as conjugate symmetry.
