# Solutions for all time of an equation of epitaxial growth in Lean

David M. Ambrose, *The radius of analyticity for solutions to a problem in epitaxial growth on the
torus*, [arXiv:1807.01740v1](https://arxiv.org/abs/1807.01740v1) (4 July 2018), studies the equation
$h_t = \Delta e^{-\Delta h}$ with $h(0, \cdot) = h_0$ (equations (1) and (2), page 1) on the torus. The
published version was not read.

The target is the existence sentence of Theorem 1 (page 8) in dimension 2, for the Fourier
coefficients $h_k(t)$, $k \in \mathbb{Z}^2$.

[Paper.lean](Paper.lean) gives the definitions with Mathlib only. [Challenge.lean](Challenge.lean)
states the target. [Solution.lean](Solution.lean) proves it with the maintained example.

| Target | Claim |
|---|---|
| `epitaxial_global_solution` | Let $0 < \alpha < 1$ and let $h_0$ be a complex family with $h_{0,0} = 0$ and $\sum_k \lvert k\rvert^2 \lvert h_{0,k}\rvert \le (1-\alpha)/(2(2-\alpha))$. There is a family $h_k(t)$, each $h_k$ continuous on $[0, \infty)$ with $h_k(0) = h_{0,k}$, such that $h_k'(t) = -\lvert k\rvert^2 E_k(t)$ for every $t > 0$ and every $k$, where $E_k(t)$ is the $k$-th Fourier coefficient of $\exp(\sum_j \lvert j\rvert^2 h_j(t) e^{i j\cdot x})$. The sum $\sum_k \lvert k\rvert^2 \sup_{t \ge 0} e^{\alpha t \lvert k\rvert} \lvert h_k(t)\rvert$ converges, and the supremum is finite for every $k \ne 0$. |

The dimension 2, the period $2\pi$ in each variable and the Euclidean norm of $k$ are chosen by the
example. The paper has every dimension and does not state the other two.

The paper has more: data with a mean different from zero, the last sentence of Theorem 1 (the
solution is analytic with radius of analyticity at least $\alpha t$), and Section 3 on $\mathbb{R}^n$.
None of this is proved here. The function $h(t, x)$ is not an object of the statement. Theorem 1 does
not claim uniqueness and the target does not either.

| Part of the proof | File |
|---|---|
| The definitions of the statement. | [Statement](../../../../RadiiPolynomial/Examples/Fourier/EpitaxialGrowth/Statement.lean) |
| The Fourier coefficients of an absolutely convergent series on the square. | [Coefficients](../../../../RadiiPolynomial/Examples/Fourier/EpitaxialGrowth/Coefficients.lean) |
| Majorants of the coefficients of products, powers and the exponential. | [Majorant](../../../../RadiiPolynomial/Examples/Fourier/EpitaxialGrowth/Majorant.lean) |
| The fixed point of the Duhamel map, by a contraction. | [FixedPoint](../../../../RadiiPolynomial/Examples/Fourier/EpitaxialGrowth/FixedPoint.lean) |
| The fixed point solves the equation. | [Analytic](../../../../RadiiPolynomial/Examples/Fourier/EpitaxialGrowth/Analytic.lean) |

The equivalence of one linear equation $x' = f - lx$ with its integral formula, and a bound of the
formula, are in
[Duhamel](../../../../RadiiPolynomial/Analysis/Calculus/Duhamel.lean). The bound of a product of two
coefficient families is in
[ConvolutionBound](../../../../RadiiPolynomial/Analysis/Norm/ConvolutionBound.lean).

## Verification and trust

The solution uses `propext`, `Classical.choice` and `Quot.sound`. It uses no native axiom, so the
package has one configuration, [config.json](config.json), which permits these three.
[Lean types and axioms](solution-types-and-axioms.log)

The three reader modules were type-checked with Lean 4.37.1 against the built library, as copies in
which the import name of `Paper` differs and the readback commands are appended. The target has the
same stored type in the challenge and in the solution. Comparator was not run. The proof placeholder
of the challenge emits a warning.
