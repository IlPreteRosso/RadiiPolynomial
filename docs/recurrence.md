# Building a product from a recurrence

Suppose you know how the coordinate acts on each mode. Do you also have
to work out every product of two modes before checking a nonlinear equation?

For the following real recurrence the answer is no. Take $P_0=1$, $P_1=x$,
and use the normalization

$$
xP_n=(1-c_n)P_{n+1}+c_nP_{n-1},\qquad
0=c_0\le c_1\le\cdots\le \tfrac12 .
$$

The term at index $-1$ is omitted. The norm of a coefficient vector is
$\sum_n w_n |a_n|$. Each coefficient occurs once. Choose a positive,
nondecreasing weight with $w_{i+j}\le w_iw_j$.

[The construction](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Product.lean)
returns a continuous bilinear map $B$ on this space. It is associative,
commutative, has the zeroth atom as unit, and has norm at most one.
When $w_0=1$ its norm is exactly one. Its columns have nonnegative entries
of sum one supported in degrees at most $i+j$. No integration measure,
table of product coefficients, or estimate on the full multiplication is an input.

## A first use

The example specializes to geometric weight $2^n$. The first two lines of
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

Use [`Model.ofRow` or `Model.geometric`](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Algebra.lean)
when the next operation expects a normed algebra. Either constructor derives
the product. If a proof already supplies $B$ with `IsProduct c B` (left unit,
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

The [realization](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Realization.lean)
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
| Normalized recurrence and the two weight laws | `Recurrence.exists_product` | Derive that pair test, the whole product, uniqueness and column properties |
| A polynomial basis already satisfying the generator row | `Recurrence.existsUnique_extension` | The product agrees with the original algebra on all finite inputs |
| A candidate bounded map into a normed algebra | `IsProduct.map_mul_of_generator` | Check the unit and just the generator row on atoms to get multiplicativity |
| A parameter $t\in[-1,1]$ and weights at least one | `IsProduct.observe` and `hasSum_of_mode` | A contractive character given by the convergent series |
| A smaller weight on the same modes | `IsProduct.reweight` | A contractive algebra map preserving every atom |
| A division budget and positive weights | `Recurrence.exists_division_iff` | Necessary and sufficient column inequalities for the linear quotient |
| A geometric weight and a limit for the recurrence | `IsProduct.hasBoundedDivision_iff` | Exact criterion for both components of the equation $f=a+xv$ |

For the [general extension tests](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/Basis.lean)
the algebraic basis can be indexed by an arbitrary type. The coefficient
space is the real weighted ℓ¹ completion. The product test assumes that the
finite algebra exists. It does not imply that an arbitrary family of
functions spans an algebra or admits a continuous product.

### Why the recurrence helps

Multiplication by $x$ gives a two-diagonal operator $S$.
The operators $P_i(S)$ commute and send the constant to the respective
atoms. The [commuting-column argument](../RadiiPolynomial/Analysis/SequenceSpace/WeightedL1/CommutingColumns.lean)
recovers the algebra laws from these observations. It needs a uniform
estimate on the operators. Fix an output degree in $P_i(S)P_j$. Its
coefficient satisfies the same three-term rule in either input. The
[triangular maximum principle](../RadiiPolynomial/Analysis/SequenceSpace/Recurrence/Linearization.lean)
propagates nonnegativity from the zeroth row. Mass one and the degree bound
then give $\|P_i(S)P_j\|\le w_{i+j}\le w_iw_j$.

This uses Szwarc's maximum principle in
[Orthogonal polynomials and a discrete boundary value problem I](https://www.math.uni.wroc.pl/~szwarc/ps/orth1.pdf),
Theorems 1 and 3, in normalized coordinates. The proof here allows zero
backward steps throughout, so it includes Taylor. For weighted extension
compare [Grilliette, Theorem 3.1.1](https://nyjm.albany.edu/j/2012/18-14p.pdf#page=8).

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

For the monotone family above let $w_n=\nu^n$, $\nu\ge1$, and $b=\lim c_n$.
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
