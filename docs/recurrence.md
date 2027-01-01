# Building a product from a recurrence

Knowing multiplication by the coordinate determines **every finite product**.
Whether that product extends to series depends on the norm. The following
construction works for a real normalized symmetric recurrence. Take
$P_0=1$, $P_1=x$ and

$$
xP_n=(1-c_n)P_{n+1}+c_nP_{n-1},\qquad c_0=0,\quad 1-c_n\ne 0.
$$

Omit the backward term at zero. These hypotheses alone give a
[polynomial basis](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Polynomial.lean).
The symmetry here is the absence of a middle term. Each forward step
raises the degree by one. `eval_poly` identifies the polynomial values with
the scalar recurrence. No orthogonality measure is required.

## From the coordinate to the product

Write $e_i$ for the sequence supported at index $i$ with value one there.
On finite sequences let $J e_n=(1-c_n)e_{n+1}+c_ne_{n-1}$.
In any associative product with unit $e_0$ and left multiplication by
$e_1$ equal to $J$, the recurrence forces left multiplication by $e_i$
to be $P_i(J)$. In particular

$$
e_i e_j=P_i(J)e_j.
$$

Why is that rule associative? The operators $P_i(J)$ commute and
$P_i(J)e_0=e_i$. A polynomial in $J$ that kills $e_0$ kills each
$e_i$ by commutation. Thus evaluation at $e_0$ identifies the algebra
of polynomial operators with the finite vectors. Composition becomes the
product above. This gives the unit, commutativity and associativity before
any estimate. The [same argument on the completion](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/CommutingColumns.lean)
uses density.

Write $g(i,j;k)$ for the entry at $k$. Applying the generator on either
side gives the same recurrence in $i$ and $j$, starting with
$g(0,j;k)=1$ for $j=k$ and zero otherwise. Thus
[Linearization.coeff](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Columns.lean)
computes an entry using finitely many recurrence steps.
[Linearization.coeff_eq_repr](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/PolynomialColumns.lean)
identifies it with the actual coefficient of $P_iP_j$ in the polynomial basis.

For example, take $c_{2j}=j/(2j+1)$ and $c_{2j+1}=1/2$, the generalized
Chebyshev system for $|x|\,dx$ ([Kahler, §3](https://arxiv.org/pdf/1812.05542#page=12)).
Here $P_2=2x^2-1$. Two applications of the generator give

$$
Je_2=\tfrac13e_1+\tfrac23e_3,\qquad
J^2e_2=\tfrac16e_0+\tfrac12e_2+\tfrac13e_4.
$$

Hence $e_2^2=(2J^2-I)e_2=\tfrac13e_0+\tfrac23e_4$.
The middle entry cancels. Discarding $e_3$ after the first step would
give a spurious $-2/3$ at $e_2$. The [column tests](../RadiiPolynomial/Examples/tests/RecurrenceColumns.lean)
check the full product and the failure of adjacent monotonicity.

## The exact test for series

Use $\|a\|_w=\sum_n w_n|a_n|$ for any strictly positive weights.
For $C\ge0$ the product extends uniquely with bilinear norm at most $C$
if and only if

$$
\sum_{k=0}^{i+j}|g(i,j;k)|w_k\le Cw_iw_j\qquad\text{for every }i,j.
$$

Test the bound on atoms for necessity. Conversely, the inequalities at $i=1$ bound
$J$ itself. The full bound controls the commuting operators, first on atoms
and then on all series. See [product_bound_iff](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Product.lean)
and [Grilliette, Theorem 3.1.1](https://nyjm.albany.edu/j/2012/18-14p.pdf#page=8)
for the underlying weighted linear extension principle. The Lean sum is
written as a series. Its terms vanish above $i+j$.

Evaluating at 1 gives signed mass one. At **unit weight** a contractive
product therefore exists precisely when all entries are nonnegative
(see `Model.unit_iff_nonnegative`). For example, $c_1=1/2$ and
$c_n=1/8$ for $n\ge2$ force $g(2,2;2)=-21/32$. This excludes contractivity at
unit weight. A negative entry alone cannot exclude a larger finite bound.

In a different row take $c_1=-1$ and $c_n=0$ otherwise. Then
$e_1^2=2e_2-e_0$, $e_1e_j=e_{j+1}$ for $j\ge2$, and
$e_i e_j=(e_{i+j}+e_{i+j-2})/2$ for $i,j\ge2$.
At unit weight the upper bound three and the column at $(1,1)$ together
give exact bilinear norm three. Giving $e_1$ weight two
and keeping the other weights one makes every column contractive.
This [signed example](../RadiiPolynomial/Examples/tests/SignedRecurrence.lean)
enters through `Model.ofColumnBound` even though the weights decrease
from degree one to degree two. As a mathematical consequence, a bound $C>0$ at $w$ is
equivalent to a bound of one at $Cw$, by scaling both sides of the test. This last
rescaling is a deduction here, outside the stated Lean results.

## Supplying a sign proof

Nonnegative columns of mass one cost at most $w_{i+j}$ when $w$ is
nondecreasing. If also $w_{i+j}\le w_iw_j$, this gives $C=1$. In the
following table $c_0=0$ and the two weight inequalities are understood.

| What is known about the row | Constructor |
|---|---|
| $c_n$ nondecreasing and at most $1/2$ | `Model.ofRow` |
| $0\le c_n\le1/2$ and $c_n\le c_{n+2}$, including zero backward steps | `Model.ofParity` |
| $0<c_{n+1}<1$ and a positive tridiagonal comparison at each degree | `Model.ofComparison` |
| Nonzero forward steps and an existing proof of nonnegative columns | `Model.ofNonnegative` |

The first route uses [Szwarc, *Orthogonal polynomials and a discrete boundary value problem I*, Theorems 1 and 3](https://www.math.uni.wroc.pl/~szwarc/ps/orth1.pdf).
The [parity criterion](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Parity.lean)
uses [Part II, Theorem 1, p. 966](https://www.math.uni.wroc.pl/~szwarc/ps/orth2.pdf#page=2)
with a finite-entry limit for zero steps. It handles the generalized
Chebyshev row for $|x|\,dx$, where $c_1=1/2>c_2=1/3$. Taking all
$c_n=0$ recovers Taylor.

For the [comparison criterion](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Comparison.lean)
put $b_0=0$ and $b_{n+1}=(1-c_n)c_{n+1}$. At each $m\ge2$ exhibit
$D>0$ with $D\le b_n+b_{n+1}$ for every $n\ge m$. Starting from
$q_0=1$, $q_1=\sqrt D$, the monic recurrence
$q_{i+2}=\sqrt D q_{i+1}-b_{i+1}q_i$ must stay strictly positive through $m$.
[Młotkowski–Szwarc, *Nonnegative linearization for polynomials orthogonal with respect to discrete measures*, Theorem 3, p. 426](https://www.math.uni.wroc.pl/~szwarc/pdf/q3.pdf#page=14)
and [Kahler–Obermaier, *A new class of orthogonal polynomials*, §§2–3](https://arxiv.org/html/2603.17983v1#S2)
motivate this test. The [alternating family](../RadiiPolynomial/Examples/tests/AlternatingRecurrence.lean)
derives such comparisons for $s_i=5^{-i}$ with $c_i=1-s_i$ on one chosen
parity and $c_i=s_i$ on the other, for $i>0$. It exceeds the half bound.
Conversely, in the generalized Chebyshev example $q_2>0$ requires $D>1/2$
while $b_2+b_3=1/2$. Each test covers a case the other misses.

The following deductions explain the scope of the comparison test.
They are mathematical consequences, beyond the library statements. If $b_i\ge\delta>0$ for
$i\ge1$, put $f_i=b_i+b_{i+1}$ and take $m=i+2$, $i\ge2$.
Two recurrence steps give
$0<q_{i+2}=(D-f_i)q_i-b_i b_{i-1}q_{i-2}$.
Since $q_i\le Dq_{i-2}$ and $D\le f_{i+2}\le2$, this would give
$f_{i+2}>f_i+\delta^2/2$ for every $i\ge2$, an impossibility.
In particular the test cannot cover a row uniformly separated from zero
and one. This excludes every strictly positive parity row with the half bound,
since $b_i\ge\min(c_1,c_2)/2$ for $i>0$. For the switch with $c_i=1-5^{-i}$ on odd degrees,
$|P_{2m}(0)|=\prod_{j=1}^m(5^{2j-1}-1)$. Thus the point evaluation at
zero is unbounded at every geometric weight in that model.

[Szwarc, *A necessary and sufficient condition for nonnegative product linearization of orthogonal polynomials*, Theorem 1](https://www.math.uni.wroc.pl/~szwarc/ps/newnote.pdf#page=5)
is an optional [dual route](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Dual.lean).
For an arbitrary array $u$ let $H_{ij}(u)$ be the difference between
the two recurrence actions at $(i,j)$. At each $1\le m\le n$, write
$u(n,m)$ identically as a nonnegative linear combination of entries
$u(i,j)$ with $j<m$, plus a signed combination of $H_{ij}(u)$ on
$0\le j\le i$, $|n-i|<m-j$. All combinations are finite. Such witnesses
for every pair are equivalent to nonnegative linearization of the product.
Here the evaluations are of array entries, distinct from values of a series at a point.
The direct constructors do not require witnesses. Import
`RadiiPolynomial.Analysis.SequenceSpace.Recurrence.Construction` for these
sign criteria, or use `Model.ofColumnBound` from `Recurrence.Algebra` for
a direct absolute bound at constant one.

## A first use

For the monotone ultraspherical family, the following example specializes to geometric weight $2^n$. The first two lines of
the proof construct the product from the order and weight. The next
step solves $f=a+xv$ with $|a|\le\|f\|$ and $\|v\|\le(4/3)\|f\|$.

```lean
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence

open RadiiPolynomial RadiiPolynomial.WeightedBasis RadiiPolynomial.Recurrence

example {d : ℝ} (hd : 0 ≤ d) {w : ℕ → ℝ} [PosWeight w]
    (hw : ∀ n, w n = 2^n) :
    ∃ B : Space w →L[ℝ] Space w →L[ℝ] Space w,
      IsProduct (ultraspherical d) B ∧ ‖B‖ ≤ 1 ∧ HasBoundedDivision B (4/3) := by
  obtain ⟨B, hB, _, bound⟩ := geometric_product _ (ultraspherical_zero d)
    (ultraspherical_monotone hd) (ultraspherical_le_half hd) (ν := 2) (by norm_num) hw
  exact ⟨B, hB, bound,
    (hB.ultraspherical_division_iff hd (by norm_num) hw (by norm_num)).mpr (by norm_num)⟩
```

Pass $B$ explicitly to the division and coordinate-square theorems. To use
the solver, unpack the last fact
as `⟨F, Q, hF, hQ, solve, mul, rule⟩`. It gives the equivalence

$$
f=a\,1+xv\quad\Longleftrightarrow\quad F(f)=a\ \text{ and }\ Q(f)=v .
$$

Here $F$ is evaluation at zero. In general it is different from reading
the coefficient at index zero. For instance $T_2(0)=-1$. The operator $Q$
annihilates constants and satisfies $Q(fg)=F(f)Q(g)+Q(f)g$.
The [division argument](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Splitting.lean)
obtains these identities by checking the coordinate columns.

## Keep the selected product through polynomial evaluation

Use the [model constructors](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Construction.lean)
for a normed algebra. For an adjacent-monotone row bounded by one half,
[`Model.ofRow` and `Model.geometric`](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Algebra.lean)
remain available. If a proof already supplies $B$ with `IsProduct c B` (left unit,
associativity and row), commutativity and $\|B\|\le 1$, use `Model.mk`.
The elements of `M.Series` carry exactly
that multiplication. Pass them to `CompPoly.evalBanach` before taking
`.raw`. The linear isometry `M.rawEquiv` forgets the chosen product.

For example, the Legendre product of the first mode with itself is
$2P_2/3+P_0/3$. On the same raw sequences at geometric weight,
Cauchy multiplication gives the second atom alone. Both expressions are
well typed. The [regression test](../RadiiPolynomial/Examples/tests/RecurrenceIntegration.lean)
checks that their constant entries are different.

```lean
import RadiiPolynomial.Analysis.SequenceSpace.Recurrence
import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core

open RadiiPolynomial RadiiPolynomial.Recurrence MvPolyBridge

example {c w : ℕ → ℝ} [PosWeight w] (M : Model c w)
    (h0 : c 0 = 0) (hc : ∀ n, c n ≤ 1/2) (hw : ∀ n, 1 ≤ w n)
    (p : CompPoly 2) (a : Fin 2 → M.Series) :
    let E := M.realize h0 hc hw
    E (p.evalBanach a) = p.evalBanach (fun i => E (a i)) :=
  CompPoly.map_evalBanach (M.realize h0 hc hw).toAlgHom p a
```

For $c_0=0$, $c_n\le 1/2$ and $w_n\ge 1$, the [realization](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Realization.lean)
is a contractive unital algebra map to continuous functions on $[-1,1]$.
Use `M.eval` for one point and `M.hasSum_eval` for the infinite series.
The raw series and all these readings use the same coefficients.
The norm of the unit equals $w_0$. The norm-one instance requires normalization.
Neither injectivity of realization nor a finite multiplication algorithm
follows from this interface.

The [two-basis example](../verification/comparator/CertificationRoutes/UltrasphericalRoot)
uses the synthetic input $g(t)=1+(4t^2-1)/16$. With $P_n=U_n/(n+1)$ the signed subtraction
gives $g-1=3P_2/16$. At weight $2^n$, this has norm $3/4$. The algebra
square-root theorem supplies a series for the positive branch. No Taylor
expansion with that weight can even agree with the branch on the real
interval. The Taylor disc contains a simple complex zero of $g$.

## Choose the entry by the data

| Data already available | Entry | Conclusion |
|---|---|---|
| Algebraic basis and a proposed linear operation | `WeightedBasis.extend_iff` | Exact norm test on the individual images |
| Finite multiplication in an arbitrary algebraic basis | `WeightedBasis.product_iff` and `product_laws` | Test the products of pairs and recover the unit and associativity by density |
| Normalized recurrence, nonzero forward steps, positive weights, absolute column bound | `product_bound_iff` and, at constant one, `Model.ofColumnBound` | The unique bounded product with the stated bound |
| $c_0=0$, nonzero forward steps, a sign proof or a sufficient criterion, and the two weight laws | [Sign constructors](#supplying-a-sign-proof), including `Model.ofNonnegative`, `Model.ofParity` and `Model.ofComparison` | A contractive product |
| Monotone normalized recurrence bounded by one half and both weight laws | `Recurrence.exists_product` | Derive that pair test, the whole product, uniqueness and column properties |
| Algebraic basis with the normalized monotone row bounded by one half and both weight laws | `Recurrence.existsUnique_extension` | The product agrees with the original algebra on all finite inputs |
| A candidate bounded map into a normed algebra | `IsProduct.map_mul_of_generator` | Check the unit and just the generator row on atoms to get multiplicativity |
| A product with $c_0=0$, $c_n\le 1/2$, $t\in[-1,1]$ and weights at least one | `IsProduct.observe` and `hasSum_of_mode` | A contractive character given by the convergent series |
| A smaller weight on the same modes | `IsProduct.reweight` | A contractive algebra map preserving every atom |
| A division budget and positive weights | `Recurrence.exists_division_iff` | Necessary and sufficient column inequalities for the linear quotient |
| Product with $c_0=0$, nondecreasing $c_n\le1/2$, $c_n\to b$, weight $\nu^n$ with $\nu\ge1$, and $K\ge0$ | `IsProduct.hasBoundedDivision_iff` | Exact criterion for both components of the equation $f=a+xv$ |

For the [general extension tests](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/Basis.lean)
the algebraic basis can be indexed by an arbitrary type. The coefficient
space is the real weighted ℓ¹ completion. The product test assumes that the
finite algebra exists. It does not imply that an arbitrary family of
functions spans an algebra or admits a continuous product.

### Which classical models does this include?

The parameters $c_n=n/(2n+d)$ for $n\ge1$, $d\ge0$, give the normalized
ultraspherical family. For $d=0,1,2$ the modes are $T_n$, Legendre and
$U_n/(n+1)$, respectively. Compare [DLMF §18.9(i)](https://dlmf.nist.gov/18.9#i).
[The Legendre comparison](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Legendre.lean)
identifies the constructed product with the existing real Gaunt model on
all series under its own weight and realization assumptions.

### Why the operator has its own test

For $0\le c_n<1$, the column norms of division after subtracting the
value at zero satisfy $q_0=0$, $q_1=w_0$ and
$q_{n+1}=(w_n+c_nq_{n-1})/(1-c_n)$ for $n\ge1$, with $c_0=0$.
A bounded extension of norm at most $K$ exists exactly when every
$q_n\le K w_n$. This part needs no product.

For any nondecreasing row with $c_0=0$ and $c_n\le1/2$, take $K\ge0$, $w_n=\nu^n$, $\nu\ge1$, and $b=\lim c_n$.
The [geometric criterion](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Geometric.lean)
reduces the test to
$$
1\le K\big((1-b)\nu-b/\nu\big).
$$
Taylor has $b=0$ and optimal bound $1/\nu$. For the ultraspherical
parameters $b=1/2$, so division is unbounded at unit weight and has norm
$2/(\nu-1/\nu)$ for $\nu>1$.

The reverse separation also occurs. For $c_0=0$ and $c_n=1/(n+1)$ at
positive indices, the generator, point readings and division are bounded
at unit weight. Yet the top coefficient of $P_mP_n$ is $mn/(m+n)$ for
$m,n>0$. At $m=n$ it is $n/2$, which cannot be absorbed by any geometric
weight. See the [control cases](../RadiiPolynomial/Examples/tests/Recurrence.lean).

## What the distinction changes in a proof

For the normalized ultraspherical parameters, $c_n$ increases to $1/2$.
The [worked problem](../verification/comparator/CertificationRoutes/RecurrenceSquare/README.md)
asks for $(x+u)^2+a=x^2+x^3/1000$. The
[application theorem](../RadiiPolynomial/Applications/Algebra/CoordinateSquare.lean)
uses $u=Q(x^3/1000-u^2)/2$ and determines the scalar separately.
At weight $2^n$ the map on the ball of radius $1/100$ has Lipschitz bound
$1/75$ and image radius at most $27/5000$. There is exactly one pair in
that class. The [physical result](../RadiiPolynomial/Examples/CertificationRoutes/RecurrenceSquare.lean)
gives $a=0$ and $t+u(t)=t\sqrt{1+t/1000}$ on the entire interval.

Reweighting transfers the witness to unit weight. On every ball of
positive radius about zero in that norm, no fixed bounded linear return
$R$ makes $v\mapsto v-R(2xv+v^2-x^3/1000)$ a strict contraction.
This failure uses the limit $b=1/2$. For powers the same obstruction is absent.
The proof compares opposite increments. It neither rules out other
validation methods nor asserts uniqueness among all unit-weight competitors.
