# From Taylor data to a cosine enclosure

The scalar IVP in Chapter 8, §8.1, equation (8.1) with the datum following
Theorem 8.1.7, is $x'=x^2-x$, $x(0)=1/2$. The cosine enclosure is a further
library result. It uses Taylor cutoff 10. The book illustrates cutoff 27.
Prescribing $x(-1)=1/2$ would change the problem.

[Paper](Paper.lean) gives the coefficient rows and the six nonzero stored
coefficients. [Challenge](Challenge.lean) asks for two results.

* `original_weight_fails` excludes a bounded linear conversion of **all**
  weight-one Taylor series preserving values on $[-1,1]$ at cosine weight two.
  Individual polynomials can still be converted.
* `enclosure` gives a unique one-sided weight-two solution of the rows.
  A competitor needs no proximity assumption. The realized path is real
  analytic around every point of $[-1,1]$ and satisfies the ODE on $(-1,1)$.
  Both the stored coefficient error and the pointwise error on $[-1,1]$
  are at most $1/10$.

The stored norm is $\sum_{j\in\mathbb Z}2^{|j|}|b_j|$. Negative slots vanish.
Evaluation reads $b_0+2\sum_{k\ge1}b_k T_k(t)$. Mirror the nonnegative
slots before convolution to compute the rows of the field. Doubling the
stored coefficients again in the norm would change the claim.

[Solution](Solution.lean) uses [Cosine.lean](../../../../RadiiPolynomial/Examples/IVP/Taylor/Example81/Cosine.lean).
The conversion threshold is $(2+2^{-1})/2=5/4$.
[CosineData](../../../../RadiiPolynomial/Examples/IVP/Taylor/Example81/CosineData.lean)
reprices the original Taylor centre and finite matrices at this weight.
This is a second enclosure of the IVP already validated at Taylor weight one.
The proof validates the solution at the larger weight and converts the centre
exactly. It retains the original radius for comparison. The same scalar
radii polynomial is already negative at $1/25000$. No later calculation
relies on this enclosure.
[FromTaylor](../../../../RadiiPolynomial/Applications/IVP/Chebyshev/FromTaylor.lean)
connects the rows to the derivative and proves uniqueness in the stored class.

The default [policy](config.json) permits only `propext`, `Classical.choice`
and `Quot.sound`. The [optional policy](config-v4.37.1-native-opt-in.json)
also permits `Example81.Cosine.residual._native.native_decide.ax_1_1`,
the finite rational residual check at weight $5/4$ used for the enclosure.
[ChallengeNative](ChallengeNative.lean) imports CosineData for that policy.
The conversion obstruction needs no residual check. The enclosure proof
requires the opt-in policy, so the two proofs together exceed the default policy. The [type and axiom listing](solution-types-and-axioms.log) records the two
proofs. Separate Lean imports gave identical elaborated challenge and
solution types. The external Comparator was not run.

From the repository root, check the four modules in a temporary directory.

```sh
(
  set -e
  lake build RadiiPolynomial.Examples.IVP.Taylor.Example81.Cosine
  reader="$PWD/verification/comparator/IVP/TaylorCosine"
  objects=$(mktemp -d)
  for module in Paper Challenge ChallengeNative Solution; do
    LEAN_PATH="$objects" lake env lean -R "$reader" -o "$objects/$module.olean" "$reader/$module.lean"
  done
)
```
