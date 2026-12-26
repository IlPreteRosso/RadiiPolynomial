# Breden's Table 1 in Lean

Proposition 2.16 concerns the real Legendre series of the positive square root
of $2-t-P_5(t)/2$ on $[-1,1]$. There is exactly one absolutely summable real
sequence that gives these values and lies within $0.074$ of the six signed
Table 1 coefficients in the sum of absolute coefficient errors.
[Proposition 2.16, Table 1, and Remark 2.17](https://arxiv.org/pdf/2203.02404#page=9)

[Paper.lean](Paper.lean) gives the exact decimals, uses zero coefficients beyond
degree five in the center, and defines the normalized Legendre polynomials via
Mathlib's shifted family. [Challenge.lean](Challenge.lean) states three targets.
[Solution.lean](Solution.lean) proves them with the maintained example.

| Target | Proof |
|---|---|
| `legendre_coefficient_enclosure` | The [Legendre certificate](../../../../RadiiPolynomial/Examples/PolynomialChaos/SquareRoot/Legendre) checks the finite signed Gaunt products in the unweighted Legendre norm. The shared radial theorem gives a square in the ball. Evaluation selects the positive branch, and orthogonality recovers every coefficient. The reader proof identifies the maintained series with the paper's raw real sequences in both directions. |
| `pointwise_enclosure` | The [even Laurent certificate](../../../../RadiiPolynomial/Examples/PolynomialChaos/SquareRoot/Analytic.lean) gives error at most $0.074$ from the center polynomial over the entire interval. Its coefficient ball uses the even Laurent norm. |
| `mean_enclosure` | The even Laurent proof also bounds the uniform mean within $0.074$ of $1.397466142483791$, as in Remark 2.17. |

## Verification and trust

The four reader modules compiled with Lean 4.37.1 against the built library,
as copies in which the import names of the reader modules
differ and the readback commands are appended.
Separate imports of `Challenge`, `ChallengeNative`, and `Solution` gave identical
stored types for all three targets. The pointwise and mean types also matched the
prior challenge. Each solution uses `propext`, `Classical.choice`, and `Quot.sound`,
plus one native arithmetic axiom. The Legendre target uses
`ChaosSquareRoot.Legendre.numeric_caps._native.native_decide.ax_1_1`.
The other two use `ChaosSquareRoot.exact_table_checks._native.native_decide.ax_1_1`.
[Lean types and axioms](solution-types-and-axioms.log)

[config.json](config.json) permits only the three standard axioms, so it rejects
each supplied proof on the axiom check. The
[native opt-in config](config-v4.37.1-native-opt-in.json) also permits the two
numerical axioms. [ChallengeNative.lean](ChallengeNative.lean) imports both
arithmetic leaves. The Lean readback verified that the imported axiom
declarations have the same types in the challenge and solution environments
and that each proof uses its own leaf.

Lake of Lean 4.37.1 has the command `lake comparator`. It needs the Linux sandbox
`bwrap`, which was unavailable on this host, so Comparator was not run. Verification here
consists of Lean elaboration and the separate type and axiom readbacks.

To compile the reader modules from the repository root, use the pinned build.

```sh
lake build RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Analytic \
  RadiiPolynomial.Examples.PolynomialChaos.SquareRoot.Legendre.Analytic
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

The challenge's three proof placeholders emit warnings during this replay.
