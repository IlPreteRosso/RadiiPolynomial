# AB-to-AAB Lorenz connection

[Problem.md](Problem.md) states the regenerated all-time connection, its two phase limits and the physical enclosures at the entry and exit of the finite flight. [Paper.lean](Paper.lean) exposes the fixed Lean goal. [Challenge.lean](Challenge.lean) leaves that goal open for Comparator. [Solution.lean](Solution.lean) applies the checked theorem to the same goal. [Solution.md](Solution.md) follows the cycle equations, invariant charts, matching and physical return.

The normal Lean build reads the tracked coefficient and witness files directly. The Fourier inverse packets use canonical Base64 and exact conjugate reflection of the omitted columns. The shooting inverse and node data contain the archived little-endian binary64 bits, decoded exactly on a dyadic grid. Lean reconstructs the interval jet table from the tracked shooting nodes and checks its recurrence and bounds. [Frozen input manifest](DataManifest.json).

The optional provenance command `uv run verify_data.py` checks the tracked bytes, restores the original sparse packets and dyadic text in memory, and recomputes the archived jet-table hash. It uses the standard library and the tracked files.

## Comparator profiles

[config.json](config.json) permits the standard three axioms. The maintained solution also uses the named native numerical checks. For the numerical comparison use [the numerical profile](config-v4.37.1-native-opt-in.json) with [ChallengeNative.lean](ChallengeNative.lean). It gives the same goal and exposes all 134 named finite numerical axioms recorded in the Lean 4.37.1 replay. [Solution type and axiom audit](solution-types-and-axioms.log).

Build with Lean 4.37.1 from the repository root.

~~~sh
lake build RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.NativeInputs
reader="$PWD/verification/comparator/Parameterization/LorenzCycleConnection"
objects="$(mktemp -d)"
lake env sh -ec '
  for module in Paper Challenge ChallengeNative Solution; do
    LEAN_PATH="$1:$LEAN_PATH" lean -R "$2" -o "$1/$module.olean" "$2/$module.lean"
  done
' sh "$objects" "$reader"
~~~

The recorded verification compiled copies of the four reader modules, with changed import names, in separate Lean environments and checked the solution’s type and axioms. The standalone Comparator program was not executed for this record.
