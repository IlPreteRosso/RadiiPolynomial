# Start a new problem

[Library guide](library-guide.md) · [README](../README.md)

Choose the exact equation, coefficient or state space, numerical description and validation step separately. A finite centre and matrix can be combined with a finite formula and proved estimates for the infinite tail; neither the exact residual nor the solution is required to have finite support. A successful finite calculation is useful only through its sound interpretation in the exact model. Failure of one check is not nonexistence. The modules below are public library imports and do not require an `Examples` import.

## Exact finite-dimensional polynomial systems and power series

Choose a problem, a numerical proposal, a coefficient model and a proposed region independently. A failed bound diagnoses this combination. It does not exclude zeros of the mathematical equation.

## Exact finite-dimensional polynomial system

Import `RadiiPolynomial.Certification.FinitePolynomial.Exact`. In namespace `RadiiPolynomial`, a `FiniteNewton n` has a rational vector `center` and an approximate inverse `inverse : Matrix (Fin n) (Fin n) ℚ` (output row first). The system is ordinary `Fin n → MvPolyBridge.CompPoly n` syntax with rational constants, variables, addition, subtraction, multiplication, scalar multiples and negatives. A `FinitePolynomialTest n` consists of the polynomial system `P`, a `candidate : FiniteNewton n` and a rational radius `r₀`. The computed `bounds` are rational. They use the signed Jacobian defect and radius-dependent derivative bounds, taking finite row maxima. `t.Accepts` tests positive radius and the strict rational margin. Small checks can use `by decide +kernel`. No separate proofs about all matrix rows are required.

For positive dimension (`[NeZero n]`), `t.enclosure R h` supplies the stronger original enclosure and derivative conclusions for the supported finite-dimensional norm-one commutative real coordinate algebra. `t.existsUnique R h` gives the unique zero of `t.field R` in the closed sup-norm ball about `t.xBarR R`. In one dimension, `t.scalar_zero R h hg` gives a scalar statement once you identify your independently named function with the single polynomial evaluation. `Real` and `Complex` use the same rational calculation. The interval checker described separately can use the same `FiniteNewton` with a box of right-hand sides. Its conclusion quantifies over the actual exact inputs in that box.

## Infinite power series

Import `RadiiPolynomial.Certification.PowerSeries.PolynomialZero` and use namespaces `RadiiPolynomial` and `MvPolyBridge`. A `SeriesPolynomial` consists of one-variable `polynomial : CompPoly 1` and `forcingCoeffs : Array ℚ` in increasing degree. At any positive geometric weight its exact equation is polynomial evaluation in the Cauchy algebra minus the decoded forcing. The numerical centre and return form a separate `SeriesNewton` with fields `N`, `centerCoeffs`, and `inverseCols : Fin (N+1) → Array ℚ`. Column j contains the coefficients in increasing output-row order. The finite block acts on 0 through N inclusive. Array reads beyond their length give zero. The library computes the tail return from the scalar derivative at the centre and checks the conditions needed for that division.

Prepare `d : SeriesPolynomialTest := ⟨equation, proposal, weightQ⟩`. The weight and centre are fixed for this calculation; the radius is an independent argument to `d.boundsAt r` and `d.Accepts r`. The acceptance predicate checks positive weight, nonzero tail symbol, centre support inside the specified head, strict head defect, positive radius and negative radii polynomial from the computed costs. A passing result does not rely on truncating the infinite derivative to a matrix. The tail estimates are part of the soundness proof. When outward bounds from an archive are required, `NewtonBoundsQ.Dominates` and `d.accepts_of_bounds` discharge the same computed test.

With `h : d.Accepts r`, `d.weight h.1` is the actual positive model weight, `d.existsUnique h` certifies the raw equation in the closed coefficient ball, and `d.root h` selects that root. `d.root_spec h` gives its ball membership and equation. For `ht : |t| ≤ (d.weight h.1 : ℝ)`, `d.observe h ht` interprets the polynomial in the real scalar algebra and bounds the difference from the centre's value by the same radius. `l1Weighted.eval_ofRatArray` evaluates a decoded rational centre or forcing as its actual finite polynomial; `l1Weighted.norm_eq_tsum` expands the geometric coefficient norm. The finite evaluation formula holds even outside this interval. The infinite root's observation requires the displayed domain. For independently named exact coefficients, `SeriesPolynomialTest.existsUnique_at` takes the required coefficient identifications. On a finite list of proposed radii, `firstAcceptedRadius d.Accepts radii` returns an optional subtype whose membership proof certifies the returned radius; `firstAcceptedRadius_none_iff` characterizes rejection of the listed radii.

## Taylor and Chebyshev IVPs

## Taylor

Import `RadiiPolynomial.Certification.IVP.Taylor` for the numerical path and
`RadiiPolynomial.Applications.IVP.Taylor.Analytic` for the physical return.

1. Supply `f : Fin L → MvPolyBridge.CompPoly L`, the rational initial value `p : Fin L → ℚ`,
   a centre row per component in increasing degree order, and a cutoff `N`.
   Each centre row has length `N + 1`. Give the rational geometric weight
   `νq` and a positive real weight `ν` with the cast identity.
2. Choose the finite return, either from an external approximation or from
   `IVP.HeadData.taylorInverseColumns N f centre`. The latter builds a
   rational candidate by solving against the column atoms, with unit pivot
   at the anchor and degree pivot in each positive Taylor row.
   `IVP.HeadData.forTaylor N f inverse centre νq hsize` builds the exact
   comparison columns as well as the finite input. Use
   `IVP.HeadData.forTaylor_agrees` to obtain the finite comparison agreement.
   For an imported comparison matrix, build `IVP.HeadData` directly and
   check `q.TaylorJacobianAgrees f` on its finite entries. The source of the
   return may differ from the source of the comparison matrix.
3. Choose `C : IVP.TaylorCertQ` and check
   `C.Checks q f p slot gridDen`. Its six clauses are the returned residual
   mass cap, chosen finite defect gate, Taylor kernel-column cap, active
   derivative Lipschitz cap, positive radius, and strict rational margin.
   Proofs can be discharged together or separately. The checker evaluates the
   actual chosen matrices. Defect exactness of generated inverse candidates
   is still checked. Specialize the slot before checking exact arithmetic.
   For `.exactCols`, check `q.ChecksZ₀ExactCols gridDen C.Z₀` directly and
   use the resulting proof as the defect conjunct of
   `C.Checks q f p .exactCols gridDen`. This clause supports a zero cap.
   The `.grid` slot can require a positive cap even for an exact finite inverse.
4. `C.certify q hν f p slot gridDen hDF h` produces the unique returned zero
   in the closed coefficient ball and the equivalence of returned zero with
   the entire raw recurrence. Instantiate the real state with
   `q.taylor ν hν`. Take a witness of the first result and apply the second
   to that witness. `IVP.x_analytic_isBallSolution_of_rows` consumes the raw
   rows and `norm_le_of_mem_closedBall` gives its trajectory bound.
   Compare physical competitors with `IVP.IsBallSolution.eqOn` on the
   original open interval. Separate analytic results consume the same
   coefficient witness.

Mathematically, at degree `n+1` the full row is
`(n+1) a[n+1] - f(a)[n]`. Its derivative uses only directions of degree
`≤ n` in the second term. This lower-triangular property in degree applies
to coupled polynomial systems as well as scalar ones. It justifies the
forward candidate generator and explains the reciprocal-degree tail. A
chosen approximate inverse can still fail the finite defect check.

## Chebyshev

Import `RadiiPolynomial.Certification.IVP.Chebyshev` for the numerical path
and `RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial` for the
physical return.

1. Supply `f : Fin L → MvPolyBridge.CompPoly L` and the same executable
   finite format with the intended Chebyshev
   storage coefficients, finite return and comparison columns.
   `ChebyshevIVP.ofHeadData q ν hν` interprets the centre in the nonnegative
   slots of bilateral storage. The use of the weighted Chebyshev algebra
   requires `Fact (1 ≤ (ν : ℝ))`. The boundary value is a rational vector
   prescribed at `−1`.
2. Choose a `ChebyshevIVP.ChebCertQ L`. Check `C.Checks q f p` directly or
   `C.ChecksK slot gridDen E q f p` with chosen per-block leakage caps.
   `data.certify` and `data.certifyK` give the unique returned zero and
   the strict finite defect needed to detect its raw rows. The Chebyshev
   leakage check prices the signed head discrepancy and non-head
   couplings. It accepts a comparison head with a nonzero discrepancy.
3. Apply `data.oneSidedRootEquiv` with the checked strict defect on the
   coefficient region. It identifies the stored root with the true raw
   root in one-sided storage. The returned map's negative slots enforce
   vanishing there. The equivalence concerns the zeros of the actual map.
4. Both checks expose the component bounds by `.centre` (also
   `ChebyshevIVP.ChebCertQ.Checks.centre` and
   `ChebyshevIVP.ChebCertQ.ChecksK.centre`). Use
   `data.norm_abar_le_of_checksCentre C h.centre` to bound the actual
   stored centre by `(C.centreCap : ℝ)`, the maximum of the rational
   component caps cast to ℝ. The same checked numbers give
   `data.abs_eval_le_of_checksCentre` and
   `data.eval_mem_closedBall_of_checksCentre`. At any selected state
   `a ∈ Metric.closedBall data.abar (C.r₀ : ℝ)`, the physical component
   bound is `(C.R i : ℝ) + K * (C.r₀ : ℝ)` and the common trajectory
   ball uses `(C.centreCap : ℝ)` in place of `(C.R i : ℝ)`. Here
   `K : ℝ` is a chosen bound on the physical evaluation operator norm.
   The centre is priced using its symmetrized coefficients. The evaluator
   bound multiplies the displacement.
5. Use `data.x_sol_isSolution_of_compPoly_of_rows_of_evalBound` for the
   trajectory of the raw root. The standard evaluator bound is 2 from
   `RadiiPolynomial.l1Chebyshev.norm_evalAtCLM_le`. Use
   `RadiiPolynomial.l1Chebyshev.norm_evalAtCLM_le_of_two_le` to take bound
   1 at `2 ≤ (ν : ℝ)`. With `K : NNReal` in this solution theorem,
   `data.norm_abar_le_of_checksCentre C h.centre` and the numerical
   inequality `(K : ℝ) * ((C.centreCap : ℝ) + (C.r₀ : ℝ)) ≤ R` supply
   the required trajectory radius. `ChebyshevIVP.IsSolution.eqOn_of_compPoly`
   compares solutions continuous on the closed interval with the
   required one-sided derivative. Its common Lipschitz region must cover
   the stated competitor class. The analytic extension at `1 < (ν : ℝ)`
   uses the same selected solution.

The T-even synthesis, neighbouring vector-field coefficients in the raw
rows, doubled degree multiplier, and anchored T/U primitive remain distinct
from the Taylor model. The shared construction supplies the finite
interpretation, common finite defect and reciprocal tail. The family checks
and physical theorem use their own operator/domain laws.

## Checks for interval input

Import `RadiiPolynomial.Certification.FinitePolynomial.Validate`. Use
`RadiiPolynomial.Certification.FinitePolynomial` as the namespace.

## Supply the equation

For an `n`-component system, set `P : Fin n → MvPolyBridge.CompPoly n`.
The syntax constructors are `.C`, `.X`, `.add`, `.sub`, `.mul`,
`.neg`, and `.smul`. Constants and scalars in the syntax are rational.
The mathematical equation for the exact real vector `b : Fin n → ℝ` is
`∀ i, (P i).evalBanach x = b i`. If you state your final equation with ordinary
real operations, identify the coordinates by reducing
`CompPoly.evalBanach` and applying ring arithmetic.

## Supply the numerical description and validation choice

- `rhs : Box n` has one LeanCert `IntervalRat` per coordinate. Construct
  each with its rational lower and upper endpoints and a proof of their order.
  The real assumption `rhs.Contains b` is coordinate membership in the box.
  `LeanCert.Core.IntervalRat.mem_def` exposes the two real inequalities.
- Pick a `RadiiPolynomial.FiniteNewton n` with `center : Fin n → ℚ` and a
  rational square `inverse` matrix. Construct `v : Validation n` with
  `toFiniteNewton := proposal`, a rational `radius` and its positivity proof
  `radius_pos`. The real region is the
  supremum-norm ball with that centre and radius. All finite sums use the
  complete range `Fin n`. Matrix entries are read as `inverse i j` with
  output row `i` and input column `j`.
- Prove `v.Checks P rhs`. This checks a rational strict inequality and
  can be executed with `by decide +kernel` on small concrete inputs.
  `v.Y P rhs` and `v.Z P` are useful diagnostics when the check fails.

To use outward dyadic endpoints, additionally import
`RadiiPolynomial.Certification.FinitePolynomial.DyadicBox` and choose the
number of fractional bits. Test `v.Checks P (rhs.roundOut bits)`. Use
`hb.roundOut bits` to express any point originally in `rhs` in the
rounded box. Both paths use exact rational operations after reading the
interval endpoints.

The `UncertainRhs` example checks the same proposal with exact rational endpoints and with eight-bit outward endpoints; a two-bit rounding fails the computed inward margin. The reported pairs `(Y,Z)` are `(1/20,3/64)`, `(13/256,3/64)` and `(1/4,3/64)` respectively. The first two checks pass; the last fails. The accepted theorems still quantify over exact inputs in the original box.

## Obtain a solution and its local uniqueness

```lean
have h := v.exists_solution P hcheck hb
```

This gives an exact `x` in the open ball that solves the equation.
Every solution in the closed ball equals `x`. The same check can be used
for each `b` in the box, with the same validation choices.

The calculation uses exact centre evaluation. It encloses each entry of
`I - A DP(x)` on the entire closed ball and takes the row sum after scoring
the absolute magnitudes of the signed results. The maximum row sum bounds the
step derivative in the supremum norm. The convex mean-value inequality supplies
the secant estimate, which gives the fixed point and detects the raw zero via
square finite-dimensional linear algebra. The caller supplies neither analytic
norm inequalities nor injectivity of the matrix.

Interval arithmetic can overestimate due to repeated variables and coarse
endpoints. A failed check concerns these particular computational bounds.
`v.norm_displacement_le`, `v.norm_defect_le`, and `v.norm_step_sub_le`
expose what was proved if another validation route needs these bounds.

## Exact finite-table interpretation

For the general finite-table route, import
`RadiiPolynomial.Analysis.NormedAlgebra.FiniteSynthesis`,
`RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation`, and, for the radial square-root validator,
`RadiiPolynomial.Applications.Algebra.SquareRoot`.

Open `RadiiPolynomial` and `MvPolyBridge`. The polynomial type is
`MvPolyBridge.CompPoly`; its operations are `MvPolyBridge.CompPoly.Ops`,
`MvPolyBridge.CompPoly.ExactDecoder` and `MvPolyBridge.CompPoly.ExactDecoder.evalWith`.
For a general finite set of atoms use `RadiiPolynomial.FiniteSynthesis.eval`,
`eval_product`, `norm_eval_le`, `norm_eval_eq` and `mass` from that namespace.
The last validation theorem is `RadiiPolynomial.SquareRoot.exists_radial_closed`.
Use `#check @RadiiPolynomial.SquareRoot.exists_radial_closed` for its
precise norm and scalar inequalities. A title such as “square root with
error” in the text does not name an additional declaration.

The special degree-row constructor is `RadiiPolynomial.DegreeRow.exactDecoder`
(import `RadiiPolynomial.Analysis.NormedAlgebra.FiniteDegreeRow`).
For an additive index monoid and lists of rational terms, see
`MvPolyBridge.FinCoeff.exactDecoder`
(import `RadiiPolynomial.Analysis.NormedAlgebra.FinCoeff`). The general
atom-pair theorem does not require its index set to be an additive monoid.

The exact equation lives in a real algebra `A`. A numerical description `D`
can store zero-padded rows, a list with repeated indices, or another executable
representation. `CompPoly.Ops D` supplies constant, addition, subtraction,
product, negation and rational scaling. Given a decoding function `D → A`,
proving `CompPoly.ExactDecoder` requires just the six primitive equations. The
theorem `ExactDecoder.evalWith` gives the equation for any `CompPoly`, including
compound signed expressions. The raw description need not carry a ring
instance. Neither the decoder nor expression compatibility supplies a norm
estimate.

## Choose the description and interpretation

- For a finite degree row, give a rational column table whose entries vanish
  for degrees above the sum of the two input degrees. In the chosen target
  algebra, show that the degree-zero atom is its unit and that each atom
  product agrees with the whole finite column. `DegreeRow.exactDecoder`
  derives every primitive interpretation law, including multiplication. It
  also supplies the zero-padding steps inside the product.
- The existing weighted Legendre algebra provides the Gaunt product, atom
  unit and support theorem. `Legendre.Series.exactDecoder` specializes the
  preceding construction. Supply the same weight as the analytic algebra.
  `Legendre.Series.coeff_decode` gives every coordinate, including degrees
  outside the stored row. `Legendre.Series.norm_decode_eq_mass` identifies
  the exact norm when given rational weights that read back as the actual
  weights. Its proof needs neither the product nor an evaluation character.
- For Cauchy multiplication on a commutative additive monoid, use the existing
  `FinCoeff` atom list and `FinCoeff.exactDecoder`. Specify the monoid map
  `Multiplicative I →* A` whose values are the actual atoms. The decoder
  collects repeated indices in the finite monoid algebra before synthesis.
  `FinCoeff.decode_eq_eval` reads the resulting sum on any finite set that
  contains every nonzero coefficient.

For a finite synthesis with coordinates `cᵢ`, the inequality
`‖eᵢ‖ ≤ wᵢ` gives the upper bound `Σ |cᵢ|wᵢ`, including when two marks
overlap. To use equality, supply the target's actual coordinate functionals
with the Kronecker-delta readback and the target norm's weighted coordinate-sum
law. A contractive algebra realization into a different marked algebra does
not transfer an exact norm or a coefficient ball. Similarly, a sum on only
part of an atom product is a truncation until its omitted part is proved zero
or accounted for in a separate enclosure.

## Supply the numerical and analytic work

A new caller declares the finite descriptions, evaluates the residual and
defect expressions with `CompPoly.evalWith`, then checks the signed output's
mass or a sound upper bound. It supplies support or shape checks for the
selected representation where required. For the preconditioned square-root
equation the existing syntax gives the quantities
`a * (c * c - input)` and `1 - 2 * a * c`. Bounds on the two decoded values
and on `a` give the three inputs for the algebra validation theorem. Their
actual numerical sizes are determined by the supplied data, and the validation
theorem still requires the radius and strict radial inequalities.

After validation the observation map must give the intended value of
`input`, identify the center and prove the required sign and enclosure at the
physical point. Legendre uses its character on the interval and orthogonality
for uniqueness of coefficients. Laurent uses its even subalgebra, the
Joukowski generator and the corresponding real character. Changing the
numerical representation does not remove these analytic obligations.

## Shared exact and relational interpretation

Import `RadiiPolynomial.Algebra.Polynomial.CompPoly.Interpretation`. Provide
one `MvPolyBridge.CompPoly.Ops` for each interpretation and a relation
`R : D → A → Prop` between their values. Prove
`MvPolyBridge.CompPoly.Ops.Relates` by giving its six primitive faces.
The constants are related without premises. Each other operation carries
related operands to related outputs. Supply a related input at every
variable. `MvPolyBridge.CompPoly.Ops.Relates.evalWith` then relates the
outputs of `CompPoly.evalWith` for the whole expression.

On an exact real algebra, the model operations are
`MvPolyBridge.CompPoly.Ops.realAlgebra`. The theorem
`MvPolyBridge.CompPoly.evalWith_realAlgebra` identifies their interpretation
with `CompPoly.evalBanach`. The existing `ExactDecoder` constructor and
field names are available. Its relation is the graph
`fun d x => decode d = x`. Use `ExactDecoder.relates` to specialize the shared soundness theorem to graph relations. `ExactDecoder.evalWith` derives expression equality using this
same relational theorem.

The LeanCert adapter uses `R I x` given by membership of the exact real
value in the rational interval. Import
`RadiiPolynomial.Certification.FinitePolynomial.Interval` and use
`RadiiPolynomial.Certification.FinitePolynomial.mem_evalInterval` with
the point's coordinate membership proofs. The relation can have multiple
exact values even at one description. Evaluation supplies containment for
every related input. Actual existence and quantitative validation remain
separate theorems.

## Ready recipe for a finite index type

Import `RadiiPolynomial.Analysis.NormedAlgebra.FiniteTable` for a finite
type `I` with decidable equality. A description is a full rational row
`I → ℚ`, indexed by its marks. Supply the unit index, the rational
product column `I → I → I → ℚ`, and the actual atoms `I → A` in the
real algebra. Prove that the unit atom is the unit and each product of
two atoms is the synthesis of its whole column. In the namespace
`RadiiPolynomial.FiniteTable`, `exactDecoder` gives every primitive
decoder equation for `ops unitIndex column` and `decode atom`. These
equations include addition, subtraction, rational scaling and constants.
The caller does not re-prove them.

The table uses all indices, so input and output bounds need no support
cut on `I`. This recipe assumes a distinguished unit atom. The
lower-level `Ops.Relates` or `ExactDecoder` route allows a different
constant representation. For a natural-degree index with finite,
zero-padded data, use the degree-row route. Norm transfer still requires
a separate bound or coordinate-sum proof, as in the
original reader instructions.

## Validation and physical transport

Work with the exact state type $X$, step $T:X→X$, and raw solution predicate $P:X→\mathrm{Prop}$. The step may already be a solution operator, or may be $x↦x-A(Fx)$ with a distinct residual type. When the exact step is defined on a subtype, use that subtype as $X$ and prove completeness of its invariant subset in the chosen metric. The numerical input must give sound bounds about this step.

## Getting a raw solution

1. Choose a complete invariant set $S$ within a comparison set $U$. Supply a point of $S$, the inclusion $T(S)⊆S$, and $d(Tx,Ty)≤q\,d(x,y)$ on $U$ with $q<1$. Applying `exists_fixedPoint_of_mapsTo` gives a fixed point in $S$, unique among fixed points in $U$.
2. Applying `exists_solution_of_mapsTo` returns the raw predicate. Its detector proves $Tx=x⇒P(x)$ for $x∈S$. The reverse implication $P(y)⇒Ty=y$ is required solely for $y∈U$. Use the actual local injection or row-detection argument when the step contains a return operator. A square finite-dimensional linear return can use `injective_of_return_secants` or `exists_zero_of_return_secants` for a ball of positive radius. A rectangular or infinite-dimensional return still needs its own detection argument.
3. For balls, `exists_solution_of_closedBall` derives invariance from bounds $Y≥d(Tc,c)$ and $b≥d(Tx,Tc)$ on the closed ball of radius $r$, with $Y+b≤r$. The selected witness lies in the closed ball of radius $Y+b$, and raw competitors lie in the closed ball of radius $r$. A strict inequality gives open-ball location. If the centre displacement uses the same pairwise estimate, `exists_solution_of_ball_contraction` derives $b=qr$. For a finite product, `box_fixedPoint_of_secants` takes an invariant box, a nonnegative matrix $K$ of pairwise bounds, and an auxiliary positive scaling $η$ with $Kη<η$. The scaling can differ from the box radii. Derivative bounds supply the pairwise estimates through the ball and box producers. For a bounded diagonal quadratic, `dist_quadStep_le` uses the centre linear approximation and the norm of the symmetrized preconditioned bilinear map.
4. The theorem `dist_center_le_of_fixedPoint` encloses an existing fixed point by $Y/(1-q)$ using only its comparison to the centre with factor $q<1$. To translate an old within-derivative bound, apply the mean-value inequality on the segment from the centre to the selected point. The bounded control `ValidationChecks.derivative_uniform_closedBall` has the old type and uses this recipe.

## Realization and target competitors

Carry the selected $x$ through the exact realization $φ$ and use the verified compatibility law to prove $Q(φ(x))$. If the realization has global Lipschitz bound $L$, Mathlib's `LipschitzWith.mapsTo_closedBall` sends the enclosure to the ball of radius $Lr$ at $φ(c)$. For a local bound, compare $φ(x)$ and $φ(c)$ in its domain. If the reference output differs from $φ(c)$, bound that distance separately.

The theorem `existsUnique_solution_image` gives uniqueness among target solutions in $V$ when every $y∈V$ satisfying $Q(y)$ admits a source solution $z∈U$ with $φ(z)=y$. It consumes coverage of the stated competitor class. When the exact models are isometrically equivalent, `existsUnique_zero_transport` derives coverage from the inverse and the raw-zero equivalence. With the same state and region, use `existsUnique_congr` with the exact predicate equivalence. A realization law gives physical existence, and a separate uniqueness theorem in the physical space can establish physical uniqueness.

The exact equation, invariant region, residual return, realization, finite checks and analytic tail contribute separate evidence. In particular, the detector requires more than surjectivity of a rectangular return, and a coordinate-level error bound gives no additional physical uniqueness.

## Representation, detection and physical meaning

`lpOneAlg.liftCLM` extends bounded values on weighted atoms, and `lpOneAlg.liftAlgHom` additionally requires the unit and multiplication laws. A separate weighted `ℓᵖ` state can carry `WeightedLp.symbolAction₀` without being an algebra. Evaluation, its norm and compatibility with an action are additional facts. In particular, a coefficient-algebra character does not by itself provide a bounded observation on a separate state.

A returned zero yields a raw equation only through the appropriate detector: in square finite dimension strict pairwise secants on a positive ball can supply injectivity; finite-head plus nonzero tail and other infinite-dimensional cases use their own proof. A Chebyshev one-sided zero-extension theorem concerns the raw coefficient rows, not a claim that arbitrary bilateral storage is the physical even algebra. Realization then uses the relevant evaluation, polynomial and primitive laws. A physical uniqueness statement requires coverage of the physical competitors or a separate physical uniqueness theorem. The Taylor open-interval and Chebyshev closed-interval/one-sided solution classes are different; preserve their domains and anchors.

`Ops.Relates` can be vacuously true for an empty input description. For a conclusion about an actual input, provide its membership or relatedness. Exact interpretation, interval containment, analytic tails, validation and physical return are distinct proof obligations. The provided interval validator is for square real polynomial systems with additive right-hand-side boxes in the sup norm; it is not a general nonlinear interval solver. A coarse outward enclosure may fail a check even when a finer one passes.

## Migration from the previous routes

- `IVP.StdIVPData` / `StdIVPDataQ` and `ChebyshevIVP.StdChebIVPData` are replaced by common `IVP.HeadData` and basis-specific data and checks. No raw Taylor recurrence is imposed on the Chebyshev model.
- `Applications.FiniteDimensional.Polynomial` and `Scalar` move to `Certification.FinitePolynomial.Exact`; the common proposal is `RadiiPolynomial.FiniteNewton` from `Applications.FiniteDimensional.NewtonData`.
- `Core.Aposteriori` is retired; `RadiiPolynomial.dist_center_le_of_fixedPoint` in `Core.FixedPoint` is the centre-bound service, and the Fourier quadratic family supplies `Fourier.Quadratic.exists_rawF_enclosure`. The optional Lorenz matrix-injectivity theorem remains separate.
- `Examples.PolynomialChaos.SquareRoot.Radial` moves to `Applications.Algebra.SquareRoot`, with `RadiiPolynomial.SquareRoot.exists_radial_closed`. The Legendre and Laurent instances retain their own norms and observations.

These are migration descriptions, not blanket aliases for former theorem types. Consult the named source and the example's current statement before changing a consumer.


## Worked comparisons

The normal root `import RadiiPolynomial` exposes mathematical and certification APIs. Import `RadiiPolynomial.Examples.CertificationRoutes` explicitly for examples that compare two encodings, two coefficient bases or two uniqueness regions. The small uncertain-right-hand-side example additionally ships in the standard example group.

- `RadiiPolynomial.Examples.CertificationRoutes.MeasuredPair` certifies roots for exact and outward-rounded measurements. At a rational singleton, the same proposal also validates the exact equations via `FiniteNewton.existsUnique_rhs`. `MvPolyBridge.CompPoly.SystemSolves.map` carries a real solution to the complex algebra; complex uniqueness uses a separate certificate in the complex ball.
- `RadiiPolynomial.Examples.CertificationRoutes.InverseSeries` checks alternate proposed radii, solves an infinite coefficient equation, and uses the same root for its physical equation and error bound.
- `RadiiPolynomial.Examples.CertificationRoutes.MarkedSquareRoot` decodes a two-mark table into an algebra with overlapping marks. The table supplies multiplication, while its weighted coefficient mass is only an upper bound on the ambient norm.
- `RadiiPolynomial.Examples.CertificationRoutes.RegionalVolterra` validates on a complete invariant set and compares competitors on a larger domain, then returns the integral solution to its differential equation.
- `RadiiPolynomial.Examples.IVP.Rotation.Comparison` compares independently certified Taylor and Chebyshev trajectories in the same physical time. Endpoint continuity extends the comparison to the right endpoint; it does not extend the Taylor differentiation theorem beyond its original domain.
