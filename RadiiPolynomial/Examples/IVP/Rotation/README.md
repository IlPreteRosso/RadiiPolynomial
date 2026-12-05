# A coupled rotation in Taylor and Chebyshev coefficients

The IVP has equations `u' = -v` and `v' = u` with initial value `(1, 0)` at time zero. Both certificates first
establish a zero in an infinite coefficient space using exact finite
arithmetic. ODE uniqueness then identifies each certified trajectory with
`(cos t, sin t)`.

| Import | Coefficient certificate | Physical conclusion |
| --- | --- | --- |
| `RadiiPolynomial.Examples.IVP.Rotation.Taylor` | `Rotation.Taylor.returned_zero_and_detection` and `raw_zero_unique` use cutoff 4, weight $1/4$, and radius $1/10000$. | `Rotation.Taylor.certified_rotation` returns the same witness on $(-1/4,1/4)$. |
| `RadiiPolynomial.Examples.IVP.Rotation.Chebyshev` | `Rotation.Chebyshev.raw_existsUnique` uses cutoff 4, weight 2, and radius $1/4096$ in the pullback of the bilateral storage ball. | `Rotation.Chebyshev.certified_rotation` returns the same witness on $[-1,1]$ in the normalized coordinate $s$, with anchor at $-1$ and field divided by 8. |
| `RadiiPolynomial.Examples.IVP.Rotation.Comparison` | `Rotation.certified_trajectories_agree` carries both raw coefficient witnesses and the Taylor returned equation. | The two trajectories agree for every `t` in `[0, 1/4]` at corresponding times $s=8t-1$. |

## Building another certificate with these interfaces

**Taylor.** Supply the rational initial vector, polynomial field, finite
centre arrays and a matching positive geometric weight. This example uses
`IVP.HeadData.taylorInverseColumns` for the inverse candidate and
`IVP.HeadData.forTaylor` plus `forTaylor_agrees` for the comparison columns.
It chooses `IVP.TaylorCertQ` and verifies each `Checks` clause at
`.exactCols`, including the zero finite-defect cap. The specialized defect
predicate is computable after reducing `Certification.Rational.DefectBy`.
The call to `IVP.TaylorCertQ.certify` yields the unique returned zero in the
ball and detects the full raw recurrence. The raw solution theorem and the
norm bound on that witness feed `IVP.x_analytic_isBallSolution_of_rows`.
The actual rotation field supplies the global Lipschitz bound used for
comparison with sine and cosine.

**Chebyshev.** Supply the rational initial vector at $-1$, polynomial
field in normalized time, and the centre, return and comparison columns in
`IVP.HeadData`. In [Chebyshev/Numbers.lean](Chebyshev/Numbers.lean), the
array entry `blocks[l][j][k][i]` is output component `l`, input component
`j`, column `k`, and row `i`. The physical expansion doubles positive
stored modes. The chosen `ChebyshevIVP.ChebCertQ` is checked by
`C.Checks q f pQ`. The specialized `certify` yields the stored root and
finite strict defect for `oneSidedRootEquiv`. The checked centre cap
bounds the actual stored centre through `norm_abar_le_of_checksCentre`.
At weight 2 the evaluator is contractive. This bound, the coefficient ball
and the raw rows feed
`x_sol_isSolution_of_compPoly_of_rows_of_evalBound`. Physical uniqueness
compares trajectories continuous on $[-1,1]$ in the radius-2 ball, with
right-sided derivatives on $[-1,1)$.

**Agreement.** Both proofs use their own physical uniqueness results.
The Taylor power series is continuous at $t=1/4$ because each term is
uniformly bounded on the closed interval by its summable weighted
coefficient. Thus the open-interval identity with sine and cosine extends
to the right endpoint by continuity. The comparison is an equality of
observed functions at corresponding physical times.
