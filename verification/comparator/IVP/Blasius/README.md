# The Blasius approximation of Costin and Tanveer on [0, 5/2] in Lean

O. Costin and S. Tanveer, *Analytical approximation of Blasius' similarity solution with rigorous
error bounds*, [arXiv:1303.1416v1](https://arxiv.org/pdf/1303.1416v1), study the solution of

$$F''' + F F'' = 0, \qquad F(0) = F'(0) = 0, \quad F''(0) = 1$$

(equations (4) and (5), page 2). Proposition 2 (page 4) compares it on $[0, 5/2]$ with an explicit
polynomial $F_0$, given by (7), (8) and (11) (pages 2 and 3). The bounds are (14) (page 3):
$|F - F_0| \le 4 \cdot 10^{-6}$, $|F' - F_0'| \le 4.5 \cdot 10^{-6}$, $|F'' - F_0''| \le 3.5 \cdot 10^{-6}$.

Only the interval $[0, 5/2]$ is treated. Theorem 1 of the paper on the half line is out of scope:
nothing is stated for $x > 5/2$.

[Paper.lean](Paper.lean) gives the equation, the polynomial and the bounds, with Mathlib only.
[Challenge.lean](Challenge.lean) states two targets. [Solution.lean](Solution.lean) proves them with
the maintained example.

| Target | Claim |
|---|---|
| `blasius_approximation` | A solution on $[0, 5/2]$ exists, and $F_0$ approximates it with its first two derivatives within the bounds. |
| `blasius_every_solution` | Every solution on $[0, 5/2]$ has these bounds. Two solutions agree on the interval; their values outside it are not compared. |

A solution is given by $F$ and its first three derivatives. At the two ends of the interval the
derivatives of $F$ are one-sided. The derivatives of $F_0$ are those of the polynomial on the real
line, which at the ends equal the one-sided ones.

| Part of the proof | File |
|---|---|
| The printed numbers, with the page of each, and the centre. The centre is not in the paper. | [Numbers](../../../../RadiiPolynomial/Examples/IVP/Chebyshev/Blasius/Numbers.lean) |
| One zero of the Chebyshev coefficient map in a ball about the centre, of computed radius at most $15 \cdot 10^{-7}$, from one compiled check; and the centre against $F_0$, $F_0'$, $F_0''$, in the kernel. | [Certificate](../../../../RadiiPolynomial/Examples/IVP/Chebyshev/Blasius/Certificate.lean) |
| The solution in the variable $x$, the bounds, and every solution. | [Analytic](../../../../RadiiPolynomial/Examples/IVP/Chebyshev/Blasius/Analytic.lean) |

## The numerical input

The centre is chosen by the example: three rows of 21 integers, which are $2^{60} a_k$ for
approximations $a_0 + 2 \sum_{k=1}^{20} a_k T_k(t)$ of $F$, $F'$, $F''$ in the time
$t = \tfrac45 x - 1$, so $x = \tfrac54 + \tfrac54 t$. The stored $a_k$ are undoubled: the factor 2 is
in the formula, and the row of $x$ is $(\tfrac54, \tfrac58)$.

The integers come from a floating-point computation: the power series of the solution at 0, cut after
140 terms, at 128 Chebyshev nodes, and the discrete cosine sum. No proof uses this origin. The
certificate checks the integers. [verify_data.py](verify_data.py) repeats the computation, compares
the integers with the coefficients of the cut series in exact arithmetic, and checks the row
convention, the change of time, and the agreement of [Paper.lean](Paper.lean) with the example. It
needs Python 3 without packages.

```sh
python3 -I -B verification/comparator/IVP/Blasius/verify_data.py
```

The repeated floating-point computation can differ in the last digits on another machine; the script
prints the number of equal integers and does not require all of them.

The error of the claim has two parts. The radius of the coefficient ball is at most
$15 \cdot 10^{-7}$, and this gives $2 \cdot 15 \cdot 10^{-7}$: at the weight $13/10$ the evaluation
at a time in $[-1, 1]$ has norm at most 2, and the bound 1 of the library needs a weight of at least
2. The centre differs from the polynomial by at most $3 \cdot 10^{-7}$. The sum is
$3.3 \cdot 10^{-6}$ for each of the three functions.

## Verification and trust

Each solution uses `propext`, `Classical.choice`, `Quot.sound` and one native arithmetic axiom,
`RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.checks._native.native_decide.ax_1_1`.
[Lean types and axioms](solution-types-and-axioms.log)

[config.json](config.json) permits only the three standard axioms, so it rejects both proofs on the
axiom check. The [native opt-in config](config-v4.37.1-native-opt-in.json) also permits the native
axiom. [ChallengeNative.lean](ChallengeNative.lean) imports the certificate, so that this axiom is
present in the challenge environment.

The four reader modules were type-checked with Lean 4.37.1 against the built library, as copies in
which the import names of the reader modules differ and the readback commands are appended. Both
targets have the same stored types in `Challenge`, `ChallengeNative` and `Solution`, and the native
axiom has the same type in the last two. Comparator was not run.

To compile the reader modules from the repository root, use the pinned build.

```sh
lake build RadiiPolynomial.Examples.IVP.Chebyshev.Blasius.Analytic
reader="$PWD/verification/comparator/IVP/Blasius"
objects=$(mktemp -d)
(
set -e
for module in Paper Challenge ChallengeNative Solution; do
  LEAN_PATH="$objects" lake env lean -R "$reader" \
    -o "$objects/$module.olean" "$reader/$module.lean"
done
)
```

The two proof placeholders of the challenge emit warnings.
