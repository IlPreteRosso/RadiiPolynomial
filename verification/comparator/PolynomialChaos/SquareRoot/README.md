# Breden’s Table 1 in Lean

The paper uses six printed Legendre coefficients to approximate the positive square root of
\(2-t-P_5(t)/2\) on \([-1,1]\). The two reader-facing claims are a uniform error at most
\(0.074\) and a uniform mean within \(0.074\) of \(1.397466142483791\).
[Proposition 2.16, Table 1, and Remark 2.17](https://arxiv.org/pdf/2203.02404#page=9)

1. [Paper.lean](Paper.lean) records the input, the six signed center coefficients as exact
   decimals, and the uniform probability integral. It imports Mathlib.
2. [Challenge.lean](Challenge.lean) states the two targets from those definitions and
   leaves their proofs open. The two `sorry` placeholders mark the targets for Comparator.
3. [Solution.lean](Solution.lean) proves both statements using the maintained Breden
   declarations. It verifies the two polynomial identities between the independent paper
   inputs and the library’s recurrence-based polynomials.

The maintained proof checks the finite rational data in `Numbers.lean`, transports the bounds
to the coefficient algebra in `Certificate.lean`, and proves a unique coefficient root in the
closed even Laurent ball in `Face.lean`. `Analytic.lean` evaluates that root, selects the positive
branch, and integrates the physical error. This wrapper covers the pointwise and mean results.
Breden's coefficient claim uses the Legendre norm and is outside these targets.
[Maintained example at 19792cf](../../../../RadiiPolynomial/Examples/PolynomialChaos/SquareRoot)

## Verification and trust

The Lean pin is `leanprover/lean4:v4.34.1` and the dev source pin is
`19792cf310d758d1baef08be14b3d75ae952358f`. The two wrappers were compiled in separate Lean
environments against its prebuilt objects. The printed target types agree, and both solution
proofs depend on `propext`, `Classical.choice`, `Quot.sound`, and the single generated axiom
`ChaosSquareRoot.exact_table_checks._native.native_decide.ax_1_1`.
[Lean types and axioms](solution-types-and-axioms.log)

To check these files with the existing library build, run the following from the
repository root. The first command prepares the example if it has not yet been built.
Each subsequent Lean invocation uses the root package and writes the reader modules
to a temporary directory.

```sh
lake build RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Analytic
reader="$PWD/verification/comparator/PolynomialChaos/SquareRoot"
objects=$(mktemp -d)
(
set -e
for module in Paper Challenge ChallengeNative Solution; do
  LEAN_PATH="$objects" lake env lean -R "$reader" \
    -o "$objects/$module.olean" "$reader/$module.lean"
done
)
```

The four placed modules were replayed this way against the prebuilt example.
Separate imports of the challenge and solution reproduced the target types and
the solution axiom report above.

- [config.json](config.json) is the strict three-axiom policy. On the basis of the Lean audit,
  this maintained proof requires an additional axiom and is ineligible under that policy.
- [config-v4.34.1-native-opt-in.json](config-v4.34.1-native-opt-in.json) is an unrun alternative
  for an explicit decision to trust the native arithmetic check. Legacy Comparator compares
  allowed declarations across both environments, so [ChallengeNative.lean](ChallengeNative.lean)
  imports the pinned Numbers module and its transitive dependencies. The two mathematical
  statements still come from Challenge and Paper. The exact generated name is version-specific.
  [Legacy Comparator source](https://github.com/leanprover/comparator/blob/master/Main.lean)

Comparator was unavailable on the pinned local setup. The standalone legacy executable, compatible
exporter and Linux sandbox were absent. The core `lake comparator` command starts with Lean 4.35.
The evidence here is Lean elaboration, matching printed types, and a transitive axiom audit.
[Comparator documentation](https://github.com/leanprover/comparator)
