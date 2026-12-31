# A small correction at a double zero

Can one series correct $t$ on the entire interval $[-1,1]$, including the point where
the derivative of the square map vanishes? For each real $d\ge 0$, use $P_0=1$,
$P_1=t$ and

$$
tP_j=(1-c_j)P_{j+1}+c_jP_{j-1},\qquad c_j=\frac{j}{2j+d},\quad j\ge1.
$$

For example $d=0$ gives first-kind Chebyshev and $d=1$ gives Legendre.
Each mode has value one at $t=1$. Find a real scalar $a$ and a correction
$z(t)=\sum_{n\ge0}u_nP_n(t)$ satisfying

$$
(t+z(t))^2+a=t^2+t^3/1000,\qquad \sum_{n\ge0}|u_n|\,2^n\le 1/100.
$$

The [challenge](Challenge.lean) asks for a witness with $a=0$ and
$t+z(t)=t\sqrt{1+t/1000}$. The sign on the negative half matters.
Squaring this formula checks the equation, but still leaves the full weighted
coefficient bound and convergence of the expansion to prove. The coefficients
may depend on $d$ and must work simultaneously at every point of the interval.

[Paper.lean](Paper.lean) fixes the synthetic inputs using Mathlib alone.
[Solution.lean](Solution.lean) uses the [example](../../../../RadiiPolynomial/Examples/CertificationRoutes/RecurrenceSquare.lean).
The reader checks the realized branch and its coefficient budget. The example
also addresses uniqueness in a coefficient ball and an obstruction to strict
contraction in the unweighted norm. These are separate claims.

From the package root, use the pinned Lean toolchain to check each side separately.

```sh
lake build RadiiPolynomial.Examples.CertificationRoutes.RecurrenceSquare
reader="$PWD/verification/comparator/CertificationRoutes/RecurrenceSquare"
objects=$(mktemp -d)
(
  set -e
  for module in Paper Challenge Solution; do
    LEAN_PATH="$objects" lake env lean -R "$reader" \
      -o "$objects/$module.olean" "$reader/$module.lean"
  done
)
```

The placeholder in Challenge emits a warning. These commands elaborate the
files. The separate Comparator executable was unavailable. [config.json](config.json) specifies how to compare
the two declarations and restrict solution axioms to `propext`,
`Classical.choice` and `Quot.sound`.
