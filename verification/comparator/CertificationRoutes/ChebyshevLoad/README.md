# How much signed load can the unknown coefficients carry?

On $[-1,1]$ let $f(x)=\sum_{n\ge0}a_n T_n(x)$, with $T_n(\cos\theta)=\cos(n\theta)$.
Use each coefficient once, including the constant. The exact synthetic inputs are

$$
(a_0,\ldots,a_4)=(1/2,-1/4,3/4,1/8,-1/2),\qquad
\sum_{n\ge5}|a_n|\le 1/1000.
$$

Find a rational interval of width at most $1/5000$ for the ordinary signed integral
$\int_{-1}^1 f(x)\,dx$ for **every** such series. Can either end be improved?

[Paper.lean](Paper.lean) gives the data and integral using Mathlib alone. The filename
follows the reader convention. This is a synthetic uncertainty problem.
[Challenge.lean](Challenge.lean) states four unweighted and three weighted claims independently of the proof.

| Target | Conclusion |
|---|---|
| `regularity` | The series converges at each point of the closed interval and defines an integrable function there. |
| `enclosure` | The load lies within $1/17500$ of $17/30$. |
| `endpoints` | Both endpoints occur. |
| `optimal_width` | The width $1/8750$ meets the tolerance and is minimal even among intervals with real endpoints. |

Odd modes integrate to zero. Even modes have integral $2/(1-n^2)$, so the
first five terms contribute $1-1/2+1/15=17/30$. The largest absolute omitted
integral is $2/35$ at degree six. Concentrating the tail there with coefficient
$+1/1000$ gives the lower endpoint and $-1/1000$ gives the upper endpoint.

## A separate weighted budget

Keep the five coefficients and replace the tail constraint by
$\sum_{n\ge5}2^n|a_n|\le1/1000$. Both calculations use this same assumption.
Replacing the weights by $2^5$ gives the radius $1/560000$ in
`unweighted_relaxation`. Since the integral of $T_5$ vanishes, the largest
integral per unit cost is $(2/35)/2^6$. Thus `weighted_enclosure` gives
radius $1/1120000$. The two choices $a_6=\pm1/64000$ with all other omitted
coefficients zero give `weighted_endpoints`. These are smaller tails than
the unweighted class permits.

[Solution.lean](Solution.lean) uses the [example](../../../../RadiiPolynomial/Examples/CertificationRoutes/ChebyshevLoad.lean)
by definitional equality. [config.json](config.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

Run the following from the repository root with the pinned toolchain.

```sh
lake build RadiiPolynomial.Examples.CertificationRoutes.ChebyshevLoad
reader="$PWD/verification/comparator/CertificationRoutes/ChebyshevLoad"
objects=$(mktemp -d)
(
  set -e
  for module in Paper Challenge Solution; do
    LEAN_PATH="$objects" lake env lean -R "$reader" \
      -o "$objects/$module.olean" "$reader/$module.lean"
  done
)
```

The seven proof placeholders in the challenge emit warnings. The challenge and
solution declare the same names in separate environments.
The separate Comparator executable was not run. These commands check the files with Lean.
