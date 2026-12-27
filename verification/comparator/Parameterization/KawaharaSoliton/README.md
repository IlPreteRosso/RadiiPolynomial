# An even solitary wave of the Kawahara equation in Lean

Matthieu Cadiot, Jean-Philippe Lessard and Jean-Christophe Nave, *Rigorous computation of solutions
of semi-linear PDEs on unbounded domains via spectral methods*,
[arXiv:2302.12877v3](https://arxiv.org/pdf/2302.12877v3), study the travelling waves of the Kawahara
equation. Equation (75) and its coefficients are on page 31, and the parameters $T = 0.35$, $c = 0.9$
are on page 35. With them the equation for a real function on the line is

$$u - \frac{1}{12}u'' + \frac{239}{2880}u'''' + \frac{15}{2}u^2 = 0.$$

Its linearization at $u$ is $DF(u)v = v - \frac{1}{12}v'' + \frac{239}{2880}v'''' + 15uv$.

[Paper.lean](Paper.lean) gives these definitions with Mathlib only. [Challenge.lean](Challenge.lean)
states one target. [Solution.lean](Solution.lean) proves it with the maintained example.

| Target | Claim |
|---|---|
| `kawahara_even_soliton` | The equation has an even nonzero solution $u$ of class $C^4$ that tends to 0 at both ends with $u'$, $u''$, $u'''$. Every $w$ of class $C^4$ that tends to 0 at both ends with $w'$, $w''$, $w'''$ and satisfies $DF(u)w = 0$ is a real multiple of $u'$. There are a real $\nu$ with $\lvert\nu + 1.145218\rvert \le 1/1000$ and an even nonzero $v$ of class $C^4$ that tends to 0 at both ends with $DF(u)v = \nu v$. |

The centre $-1.145218$, the half-width $1/1000$ and the evenness of $v$ are chosen by the example.

Not proved: a distance from $u$ to an approximation, uniqueness of $u$, an identification of $u$ with
the wave of the paper, simplicity of $\nu$, a further eigenvalue, the periodic problem, and stability
in time. The clause on the kernel is about elements of class $C^4$ that decay with their derivatives
through order 3; it says nothing about other elements, and it does not say that $u'$ is in the kernel.

| Part of the proof | File |
|---|---|
| The definitions of the statement. | [Statement](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Statement.lean) |
| Complex balls with rational data, and the proof that each operation is an enclosure. | [Arithmetic](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Arithmetic.lean) |
| The exponent data, the tables of the coefficients up to degree 20, the centre and the radius, and the list of 24 rational checks. | [Numbers](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Numbers.lean) |
| The one compiled check. | [Certificate](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Certificate.lean) |
| The exponents, the recursions of the coefficients of the wave and of the eigenfunction, and their enclosures up to degree 20. | [Coefficients](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Coefficients.lean) |
| The bound $20 \cdot 0.46^{m+n}$ of the coefficients in every degree, the symmetry, and the continuity in the eigenparameter. | [Majorant](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Majorant.lean) |
| The double series of exponentials: derivative, limit at $+\infty$ and equation, from the library module [ExponentialSeries](../../../../RadiiPolynomial/Analysis/Calculus/ExponentialSeries.lean). | [Series](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Series.lean) |
| The parameter of the even wave, by a ball contraction, and the eigenparameter, by the intermediate value theorem. | [Shooting](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Shooting.lean) |
| The even extension to the line, and the argument for the kernel. | [EvenExtension](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/EvenExtension.lean) |
| The statement about functions. | [Analytic](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Analytic.lean) |

## The numerical input

The rational numbers are in [Numbers](../../../../RadiiPolynomial/Examples/Parameterization/KawaharaSoliton/Numbers.lean): the balls of the characteristic roots, the
centre of the manifold parameter, the two coefficients of the approximate inverse of the shooting
map, the interval of the eigenparameter and the constants of the majorant. They are chosen by the
example, and no proof uses their origin. The tables of the coefficients are computed from them by
the recursions, with error radii, when the certificate runs.

## Verification and trust

The solution uses `propext`, `Classical.choice`, `Quot.sound` and the one native arithmetic axiom
`RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.checks._native.native_decide.ax_1_1`.
[Lean types and axioms](solution-types-and-axioms.log)

[config.json](config.json) permits only the three standard axioms, and not the native axiom that the
proof uses. The [native opt-in config](config-v4.37.1-native-opt-in.json) also permits the native
axiom. [ChallengeNative.lean](ChallengeNative.lean) imports the certificate, so that this axiom is
present in the challenge environment.

The four reader modules were type-checked with Lean 4.37.1 against the built library, as copies in
which the import names of the reader modules differ and the readback commands are appended. The
target has the same stored type in `Challenge`, `ChallengeNative` and `Solution`, and the native
axiom has the same type in the last two. Comparator was not run.

To compile the reader modules from the repository root, use the pinned build.

```sh
lake build RadiiPolynomial.Examples.Parameterization.KawaharaSoliton.Analytic
reader="$PWD/verification/comparator/Parameterization/KawaharaSoliton"
objects=$(mktemp -d)
(
set -e
for module in Paper Challenge ChallengeNative Solution; do
  LEAN_PATH="$objects" lake env lean -R "$reader" \
    -o "$objects/$module.olean" "$reader/$module.lean"
done
)
```

The one proof placeholder of the challenge emits a warning.
