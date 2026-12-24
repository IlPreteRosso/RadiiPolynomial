# A branch of equilibria of the Lorenz-84 model in Lean

Section 2.4 of J.-P. Lessard's lecture notes *Delay differential equations and continuation*
treats the equilibria of the Lorenz-84 model with $\alpha = 1/4$, $\beta = 4$, $\gamma = 1/2$. They are the
zeros of the map $F(\lambda, \cdot)$ of equation (18). The notes give four parameter values with
approximate equilibria, and the caption of Figure 14 gives one radius for each of the three
segments between consecutive values.

The target joins the three segments: there is one smooth curve $g$ of equilibria over
$0.8 \le \lambda \le 0.925$. At each parameter $\lambda$ of a segment, $g(\lambda)$ lies in the open ball about the point over $\lambda$ of the polygon
through the four approximate equilibria, and it is the only equilibrium in the closed ball. The
radii are $0.007$, $0.0042$ and $0.0039$ in the maximum norm.

[Paper.lean](Paper.lean) gives the equation, the exact decimals, the radii and the points of the
polygon, with Mathlib only. [Challenge.lean](Challenge.lean) states the claim.
[Solution.lean](Solution.lean) proves it with the maintained example.

| Part of the proof | File |
|---|---|
| The data, and for each segment one fixed ball with an approximate inverse of the derivative. These balls and matrices are not in the notes. | [Numbers](../../../../RadiiPolynomial/Examples/FiniteDimensional/Lorenz84/Numbers.lean) |
| The bound $0.55$ of the derivative defect on each tube, from one exact rational check on each fixed ball, and the bound $4 \cdot 10^{-4}$ of the returned residual along the polygon. | [Certificate](../../../../RadiiPolynomial/Examples/FiniteDimensional/Lorenz84/Certificate.lean) |
| One nondegenerate equilibrium at each parameter, and the smooth curve through all of them. | [Branch](../../../../RadiiPolynomial/Examples/FiniteDimensional/Lorenz84/Branch.lean) |

The passage from single equilibria to one curve is `LocalBranch.polygon` in
[LocalBranch](../../../../RadiiPolynomial/Analysis/Calculus/LocalBranch.lean).

## Verification and trust

The solution uses `propext`, `Classical.choice` and `Quot.sound`. It uses no native axiom, so the
package has one configuration, [config.json](config.json), which permits these three.
[Lean types and axioms](solution-types-and-axioms.log)

The three reader modules were type-checked with Lean 4.34.1 against the built library, as copies in
which the import name of `Paper` differs and the readback commands are appended. The target has the same stored type in the challenge
and in the solution. Comparator was not run. The proof placeholder of the challenge emits a warning.
