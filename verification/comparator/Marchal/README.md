# Marchal continuation

[Problem.md](Problem.md) states the regenerated normalized branch, its exact Lagrange fibre, and its planar transverse figure-eight endpoint. [Paper.lean](Paper.lean) exposes the marked Lean goal. [Challenge.lean](Challenge.lean) leaves the same goal open for a reader. [Solution.md](Solution.md) follows the coefficient certificate, fibre detection, real physical return, and the two endpoint checks.

The statement uses the two `Internal` namespaces. Read [SymmetrySpace.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Family/SymmetrySpace.lean) for the coefficient constraints, [Observation.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Family/Observation.lean) for the closed state, fibre and scalar readbacks, [Physical.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Family/Physical.lean) for frequency and the rotating equations, [FibreData.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Lagrange/FibreData.lean) for the exact Lagrange fibre, and [the geometry endpoint](../../../RadiiPolynomial/Examples/Marchal/Proof/Geometry/EndpointData.lean) with [its lobe definitions](../../../RadiiPolynomial/Examples/Marchal/Proof/Geometry/Lobes/LobeData.lean) for the vertical rescaling and figure-eight predicate.

## Data

The regenerated center comes from the [interval branch boxes](../../../RadiiPolynomial/Examples/Marchal/data/replay/julia/branch-interval-input.tsv). Lean reads the value columns in line order, with 21 Chebyshev modes per row and 990 rows. The row and mode columns label the entries for readers. For each supported coefficient, Lean takes the midpoint of its exported binary64 enclosure, rounds it to the \(2^{-80}\) grid, and extends the coefficient by the marked reflection and support. The reconstruction decodes the input inverse words exactly as binary64 values and rounds them first to the \(2^{-80}\) grid and then to the shipped \(2^{-52}\) grid. The nine finite inverse blocks store the resulting dyadic return. The proof uses this same dyadic return in the bounds and in the actual bounded equation. Its raw recurrence and center are the ones stated in the problem.

The dyadic files use canonical Base64 and signed base-128 integer pairs. Lean raises each integer to the common working denominator by shifting it left by 28 bits, an exact change of representation. The inverse archive layout has 286 output rows and 286 input rows, with stored parameter modes 0 through 20. The retained [head-inverse-layout.tsv](../../../RadiiPolynomial/Examples/Marchal/data/replay/julia/head-inverse-layout.tsv) and `archivedLayout_eq` in [SourceLayout.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Signed/SourceLayout.lean) give a separate provenance check of the 286 row names and time-mode order. The existence proof uses the arithmetic on the decoded inverse blocks.

The derivative input packets recover their signed coordinates and values by exact delta decoding. Signed residual rows, returned residual polynomials and grouped multiplier arrays are computed from the actual operands. The checker verifies the required polynomial, magnitude and norm identities on those arrays.

The build reads its data directly. From the repository root, the optional command below checks the archived transcripts for the derivative inputs and both decoded integer-grid hashes. If the original regeneration directory is available, passing it with the optional author-root flag also checks the binary64-to-dyadic rounding independently. [Data manifest](DataManifest.json).

~~~sh
uv run --no-project verification/comparator/Marchal/verify_data.py
~~~

The package uses the Fourier and Chebyshev truncations \(K=70\) and \(N=20\), time weight \(\nu=11/10\), and outer validation radius \(r=10^{-6}\) from Eq. (48), and Lean certifies the regenerated dyadic center and return with a sharper witness error of at most \(1/19{,}500{,}000\). [Paper source](https://arxiv.org/html/2406.17564v3) · [Companion repository](https://github.com/OlivierHnt/MarchalConjecture.jl).

The [physical-path corollary](../../../RadiiPolynomial/Examples/Marchal/PhysicalPath.lean) writes its bounds using the proof's center. The equality `CenterInput.ambient_eq_proof` identifies its ambient coefficients with the reader's center. [InputAgreement.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Center/InputAgreement.lean)

## Reader replay

Build the example at the pinned Lean 4.37.1 toolchain from the library root.

~~~sh
lake build RadiiPolynomial.Examples.Marchal.Face RadiiPolynomial.Examples.Marchal.NativeInputs RadiiPolynomial.Examples.Marchal.PhysicalPath
reader="$PWD/verification/comparator/Marchal"
objects="$(mktemp -d)"
lake env sh -ec '
  for module in Paper Challenge ChallengeNative Solution; do
    LEAN_PATH="$1:$LEAN_PATH" lean -R "$2" -o "$1/$module.olean" "$2/$module.lean"
  done
' sh "$objects" "$reader"
~~~

The [ordinary profile](config.json) permits the three standard axioms. The maintained endpoint and physical-path corollary also depend on 231 named axioms from finite checks discharged with Lean's `native_decide`. The [type and axiom audit](solution-types-and-axioms.log) lists them, and the [opt-in numerical profile](config-v4.37.1-native-opt-in.json) permits those names for the same challenge. The Lean 4.37.1 library build checked the endpoint and physical-path proofs. A separate Lean replay against that library checked the four reader modules, as copies in which the import names differ and the readback commands are appended, and the visibility of the named numerical axioms. The standalone Comparator program was not run.
