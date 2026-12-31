# Does the choice of basis affect existence in a weighted space?

Consider the positive function $f(t)=\sqrt{1+(4t^2-1)/16}$ on $[-1,1]$.
Use the weight $2^n$ in both questions.

1. Expand $f-1$ in $P_n=U_n/(n+1)$ with weighted absolute mass at most $3/5$.
   [Paper.lean](Paper.lean) defines these modes by their recurrence.
2. Can a power series with **any** finite weighted absolute mass equal $f$
   throughout the interval? Adding or subtracting the constant one preserves
   membership in either space.

The [challenge](Challenge.lean) fixes this synthetic problem using Mathlib
alone. The [solution](Solution.lean) imports the
[algebraic proof](../../../../RadiiPolynomial/Examples/CertificationRoutes/UltrasphericalRoot.lean)
and its [Taylor obstruction](../../../../RadiiPolynomial/Examples/CertificationRoutes/TaylorSquareObstruction.lean).
Both statements concern one coefficient sequence working at all points.

## Why the conclusions differ

The recurrence gives $t^2=3P_2/4+1/4$. Thus $f^2-1$ costs $3/4$ in the
chosen coefficient norm. The certificate uses center one, multiplier one
half and radius $3/4$. Its radial test reads $3/8+(3/4)^2/2=21/32<3/4$.
It gives error at most $3/5$, ensuring positivity at every point.
Uniqueness in the coefficient ball is a separate library conclusion.

A Taylor series in this space is analytic on the open complex disc of
radius two. Agreement on the real interval would force equality of the
squared series with the given polynomial by power series uniqueness at zero.
But the polynomial has a simple zero at $i\sqrt{15}/2$ inside this disc.
An analytic square has zero derivative at each of its zeros.
The obstruction concerns the stated weight. Other radii can give different
conclusions.

From the package root, use the pinned Lean toolchain to check each side separately.

```sh
lake build RadiiPolynomial.Examples.CertificationRoutes.UltrasphericalRoot
reader="$PWD/verification/comparator/CertificationRoutes/UltrasphericalRoot"
objects=$(mktemp -d)
(
  set -e
  for module in Paper Challenge Solution; do
    LEAN_PATH="$objects" lake env lean -R "$reader" \
      -o "$objects/$module.olean" "$reader/$module.lean"
  done
)
```

The two placeholders in Challenge emit warnings. These commands elaborate the
files. The separate Comparator executable was unavailable. [config.json](config.json) specifies how to compare
the two declarations and restrict solution axioms to `propext`,
`Classical.choice` and `Quot.sound`.
