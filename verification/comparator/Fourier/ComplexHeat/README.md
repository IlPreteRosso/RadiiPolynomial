# Two complex-time heat contours

[Paper.lean](Paper.lean) fixes the original signed Fourier data, the normalized increments, both coefficient equations, the comparison class and the output goal. Its imports supply the coefficient space, the physical Fourier evaluation and the archived numerical inputs. [Challenge.lean](Challenge.lean) leaves the proof open for Comparator. [Solution.lean](Solution.lean) uses the maintained theorem through the independent input specification. The challenge and solution are compiled in separate environments.

The equation and contours come from Takayasu, Lessard, Jaquette and Okamoto, §7.1, Eq. (7.2), with the coefficient ODE from Eq. (2.3). The bounds below and the two uniqueness conclusions are proved here. The original center and initial data agree with the article's data. The reconstruction uses 128 steps on each of the same two segments and proves a radius below (0.022) for this regenerated trajectory; the article's own radius (0.5765) is obtained by the article's own method and is used here only to compute the separation constant. The statement is the Fourier coefficient equation mode by mode in 256 normalized local coordinates, with continuous paths taking values in bilateral Fourier ℓ¹. Uniqueness is claimed only in this coefficient class. The proof does not compare arbitrary function-level solutions. The separation is at least (1320.987) in the original signed bilateral Fourier ℓ¹ norm, and the imaginary zero mode exceeds (166.8). The theorem produces two coefficient trajectories and distinguishes their physical profiles at the real endpoint (29/2000). Complex-time analyticity and the branching-singularity argument are separate results. [Article](https://doi.org/10.1007/s00211-022-01291-2) · [Author data](https://github.com/taklab-org/RNcnheq/blob/72d0f8519ccbca1052e62dc981417fb100684f03/verify_solution/data_upper_bound.mat)

## Uniqueness on each contour

For each increment sequence, `Follows` requires the given initial state, the joins between successive steps, and the interior equation for every integer Fourier mode. Any competitor in that class agrees with the constructed trajectory on each whole segment from 0 through 255. The path family is indexed by ℕ for convenience. Entries at indices 256 and above are arbitrary, so equality of the entire family would be too strong.

Existence uses contraction in validated path balls. Uniqueness compares any two continuous paths with the same starting value. A zero-defect Duhamel estimate identifies them as mild solutions. In the difference of the two mild equations the common initial term cancels. Boundedness of each continuous path on the compact segment controls the quadratic difference, and scalar Grönwall gives agreement. The joins propagate this conclusion through the contour. A competitor supplies no numerical enclosure or differentiability in the full state norm. Uniqueness along each prescribed contour is compatible with different values at their common endpoint.

## Verification and trust

The pinned toolchain is Lean 4.37.1. [The strict profile](config.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The maintained solution inherits the ten named native checks for numerical data listed in [the opt-in profile](config-v4.37.1-native-opt-in.json). The Volterra comparison adds no numerical checker. [ChallengeNative.lean](ChallengeNative.lean) imports the numerical modules declaring the additional axioms and uses the same challenge. Those imports are part of the opt-in trust boundary. For private declarations the log shows short names with a dagger. The opt-in file contains the full names.

Check [the statement and axiom readback](solution-types-and-axioms.log) for the endpoint under review. The comparison used separate Lean imports of the challenge and solution. The external Comparator was not run. To check the four Lean modules at the repository root, run:

```sh
lake build RadiiPolynomial.Examples.Fourier.ComplexHeat.Face
reader="$PWD/verification/comparator/Fourier/ComplexHeat"
objects=$(mktemp -d)
(
  set -e
  for module in Paper Challenge ChallengeNative Solution; do
    LEAN_PATH="$objects" lake env lean -R "$reader" -o "$objects/$module.olean" "$reader/$module.lean"
  done
)
```
