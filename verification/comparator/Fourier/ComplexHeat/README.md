# Two complex-time heat contours

[Paper.lean](Paper.lean) fixes the original signed Fourier data, the normalized increments, both coefficient equations, and the output goal. Its imports supply the coefficient space, the physical Fourier evaluation and the archived numerical inputs. [Challenge.lean](Challenge.lean) leaves the proof open for Comparator. [Solution.lean](Solution.lean) uses the maintained theorem through the independent input specification. The two reader files are compiled separately.

The fixed target is Takayasu, Lessard, Jaquette and Okamoto, §7.1, Eq. (7.2), with the coefficient ODE from Eq. (2.3). The original center and initial data agree with the article's data. The reconstruction uses 128 steps on each of the same two segments and proves a radius below (0.022) for this regenerated trajectory; the article's own radius (0.5765) is obtained by the article's own method and is used here only to compute the separation constant. The statement is the Fourier coefficient equation mode by mode in 256 normalized local coordinates, not the function-level equation. The separation is at least (1320.987) in the original signed bilateral Fourier ℓ¹ norm, and the imaginary zero mode exceeds (166.8). The theorem produces two coefficient trajectories and distinguishes their physical profiles at the real endpoint (29/2000). Complex-time analyticity and the branching-singularity argument are separate results. [Article](https://doi.org/10.1007/s00211-022-01291-2) · [Author data](https://github.com/taklab-org/RNcnheq/blob/72d0f8519ccbca1052e62dc981417fb100684f03/verify_solution/data_upper_bound.mat)

## Verification and trust

The candidate uses Lean 4.37.1. The four reader modules were type-checked against the prebuilt library, each in a separate invocation, as copies in which the import names of the reader modules differ and the readback commands are appended. Independent imports reproduced the same expanded goal in the challenge and solution environments. The solution uses the standard three axioms and ten named native checks for the numerical data. [Statement and axiom readback](solution-types-and-axioms.log)

[The strict profile](config.json) permits the standard three axioms. The maintained proof uses the ten additional checks recorded in [the numerical profile](config-v4.37.1-native-opt-in.json). In that profile, [ChallengeNative.lean](ChallengeNative.lean) also imports the numerical modules that declare those axioms. The replay confirmed that all ten declarations are available in that environment. The formal goal and initial data are in [Paper.lean](Paper.lean). The trusted scope of the numerical profile includes its additional imports.

Comparator itself has not been run on this setup. To reproduce the Lean module checks, start at the repository root with the example built and run:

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
