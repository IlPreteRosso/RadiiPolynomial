# Pinched Cahn–Hilliard continuation

[Problem.md](Problem.md) states the coefficient enclosure, the physical equation, and the integral bound. [Paper.lean](Paper.lean) imports the neutral goal and frozen inputs. [Challenge.lean](Challenge.lean) leaves that goal open for Comparator. [Solution.lean](Solution.lean) applies the maintained theorem to the same goal. [Solution.md](Solution.md) describes the proof. [Frozen inputs](../../../../RadiiPolynomial/Examples/Fourier/CahnHilliardContinuation/data/README.md) · [Julia regeneration](regeneration/README.md).

The challenge imports the definition of the Fourier coefficient family, the pinched parameter map, physical evaluation and the decoded numerical center from the shared input modules. The residual certificate, preconditioner estimates and existence proof are supplied by Solution. The input module `Numbers.lean` also decodes the finite inverse; it is an input of the proof and not an assumption of existence.

For each parameter the goal asks for some point of the square that maps to it. The library states how to read that point: the preimage is unique away from the two tips (`pinched_unique_away_from_tips`), a whole edge of the square maps to each tip (`pinched_tip_fibers`), and two points have the same image exactly when they are equal or lie on the same one of those two edges (`pinched_fiber`), all in `Analytic.lean`. The lemma `dataShape` in `Numbers.lean` checks that the two tables have 13125 and 275625 words and that every word is a finite binary64 number.

The source is §4.1, equations (54)–(57) and Figures 6–7. The reconstructed chart keeps the source spatial cutoff and uses degree 24 in each parameter, where the article uses 16. The radius \(0.0000411693\) is about the supplied degree-24 center. One coefficient family yields a \(C^2\) classical solution with both Neumann conditions at every point in the physical region, together with the stated bound on the integral. [Breden and Hénot](https://arxiv.org/html/2609.22689v1#S4.SS1).

## Comparator profiles

The strict profile [config.json](config.json) permits the standard three axioms. The maintained solution uses named native finite-data checks as well. For a numerical comparison use [the numerical profile](config-v4.37.1-native-opt-in.json) with [ChallengeNative.lean](ChallengeNative.lean), which imports the checked numerical modules that declare those axioms. The Lean 4.37.1 replay resolved all 15 named native axioms in the numeric challenge environment. It type-checked copies of the four reader modules, with changed import names and appended readback commands, against the built library. The challenge uses the independent target and the two checked witness modules. [Solution type and axiom audit](solution-types-and-axioms.log).

Prepare the comparison from a built Lean 4.37.1 checkout. From the repository root, run the four modules in separate Lean invocations:

~~~sh
lake build RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Face
reader="$PWD/verification/comparator/Fourier/CahnHilliardContinuation"
objects="$(mktemp -d)"
lake env sh -ec '
  for module in Paper Challenge ChallengeNative Solution; do
    LEAN_PATH="$1:$LEAN_PATH" lean -R "$2" -o "$1/$module.olean" "$2/$module.lean"
  done
' sh "$objects" "$reader"
~~~

Compare the elaborated goal and theorem type in separate challenge and solution environments. Audit the solution with the following commands at top level after importing `Solution`:

~~~lean
set_option pp.fullNames true
set_option pp.privateNames true
#check CahnHilliardContinuationComparator.neumann_branch_exists
#print axioms CahnHilliardContinuationComparator.neumann_branch_exists
~~~

Use the fully qualified axiom names from that audit as the permitted list for the numerical profile. Check that each name is declared in the environment of `ChallengeNative`. The reader checks use Lean. The Comparator program was not run for this package; the two configuration files are for a separate run. The statement asserts the existence of one coefficient family. It does not assert uniqueness of the family or of the solution at a parameter, dependence of the solution on the parameter, or anything about the article's order-16 center, whose enclosure is the article's own.
