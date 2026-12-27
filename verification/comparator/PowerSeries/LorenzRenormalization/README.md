# Two functional identities for the renormalization operator of Lorenz maps in Lean

Björn Winckler, *A renormalization fixed point for Lorenz maps*,
[arXiv:0908.0723v2](https://arxiv.org/pdf/0908.0723v2) (14 March 2010), studies an operator on pairs
of functions (Section 5.1, page 10). In the coordinates of Section 5.2 (page 10), with critical
exponent 2 (page 5), a pair is given by two real sequences $a$, $b$:

$$f(x) = \varphi(x^2), \quad g(x) = \psi(x^2), \qquad
\varphi(z) = \sum_k a_k \Big(\frac{z-1}{s}\Big)^k, \quad
\psi(z) = -1 + z \sum_k b_k \Big(\frac{z}{t}\Big)^k, \qquad s = 2.2,\ t = 0.5.$$

[Paper.lean](Paper.lean) gives these definitions with Mathlib only. [Challenge.lean](Challenge.lean)
states one target. [Solution.lean](Solution.lean) proves it with the maintained example.

| Target | Claim |
|---|---|
| `lorenz_renormalization_identities` | There are a scale $\lambda$ with $0 < \lambda < 1$ and absolutely summable $a$, $b$ with $\lambda = -f(f(-1))$, $\lambda f(x) = g(f(\lambda x))$ for $x \in [-1, 0]$ and $\lambda g(x) = f(f(g(\lambda x)))$ for $x \in [0, f(0)]$. Every point at which a series is evaluated lies in its closed disk. The sum of the two $\ell^1$ distances of $(a, b)$ from twenty stated decimals is at most $1/10000$. |

The twenty decimals, the bound $1/10000$ and the condition $0 < \lambda < 1$ are chosen by the example
and are not in the paper.

Theorem 2.11 of the paper has more: $(f, g)$ is there a Lorenz map, its renormalization is a
first-return map of the stated type, and the fixed point is hyperbolic. None of this is proved here.
Uniqueness, Theorem 5.3 (its ball has a centre that is not printed as numbers), the eigenvalues of
Remark 5.4, the consequences of Section 3 and Conjecture 2.10 are also out of scope.

| Part of the proof | File |
|---|---|
| The constants of the statement, the centre, the head matrix and the radius. | [Numbers](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Numbers.lean) |
| Rational polynomials with an error radius, and expressions in two unknown series with substitution. | [Arithmetic](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Arithmetic.lean) |
| Ten compiled rational checks. | [Certificate](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Certificate.lean) |
| Substitution of series, with the library's `l1Weighted.secant` for the change of the argument. | [Substitution](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Substitution.lean) |
| The equation and its secant operator. | [Equation](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Equation.lean) |
| One zero in the ball of radius $10^{-9}$ about the centre, by a contraction. | [Zero](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Zero.lean) |
| The statement about functions. | [Analytic](../../../../RadiiPolynomial/Examples/PowerSeries/LorenzRenormalization/Analytic.lean) |

## The numerical input

The centre is chosen by the example: two rows of 17 integers, which are $2^{60}$ times the
coefficients. The head matrix has 20 rows of 20 integers, which are $2^{24}$ times its entries. All
come from Newton's method in floating-point arithmetic, started at the twenty decimals. No proof uses
this origin. The certificate checks the integers. [verify_data.py](verify_data.py) repeats the
computation, checks in exact arithmetic that the twenty decimals are the first ten coefficients of
the two centres rounded to eight places, and checks that the definitions in [Paper.lean](Paper.lean)
and in the example have equal text. It needs Python 3 without packages.

```sh
python3 -I -B verification/comparator/PowerSeries/LorenzRenormalization/verify_data.py
```

The repeated floating-point computation can differ in the last digits on another machine; the script
prints the number of equal integers and does not require all of them.

## Verification and trust

The solution uses `propext`, `Classical.choice`, `Quot.sound` and the ten native arithmetic axioms
`RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.<check>._native.native_decide.ax_1_1`,
with `<check>` one of `c_A`, `c_Y`, `c_dist`, `c_f0`, `c_head`, `c_inf`, `c_lam`, `c_ok`, `c_ok0`,
`c_tail`. [Lean types and axioms](solution-types-and-axioms.log)

[config.json](config.json) permits only the three standard axioms, so it rejects the proof on the
axiom check. The [native opt-in config](config-v4.37.1-native-opt-in.json) also permits the ten
native axioms. [ChallengeNative.lean](ChallengeNative.lean) imports the certificate, so that these
axioms are present in the challenge environment.

The four reader modules were type-checked with Lean 4.37.1 against the built library, as copies in
which the import names of the reader modules differ and the readback commands are appended. The
target has the same stored type in `Challenge`, `ChallengeNative` and `Solution`, and the ten native
axioms have the same types in the last two. Comparator was not run.

To compile the reader modules from the repository root, use the pinned build.

```sh
lake build RadiiPolynomial.Examples.PowerSeries.LorenzRenormalization.Analytic
reader="$PWD/verification/comparator/PowerSeries/LorenzRenormalization"
objects=$(mktemp -d)
(
set -e
for module in Paper Challenge ChallengeNative Solution; do
  LEAN_PATH="$objects" lake env lean -R "$reader" \
    -o "$objects/$module.olean" "$reader/$module.lean"
done
)
```

The one proof placeholder of the challenge emits a warning.
