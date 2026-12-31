# Start a new problem

[Library guide](library-guide.md) · [README](../README.md)

Choose the exact equation, coefficient or state space, numerical description and validation step separately. A finite centre and matrix can be combined with a finite formula and proved estimates for the infinite tail; neither the exact residual nor the solution is required to have finite support. A successful finite calculation is useful only through its sound interpretation in the exact model. Failure of one check is not nonexistence. The modules below are public library imports and do not require an `Examples` import.

If a coordinate recurrence specifies the modes, see [the product and division tests](recurrence.md).
One gives bounded multiplication. The other decides if a constant and a multiple of the coordinate can be recovered with a prescribed bound.

For an integral from known coefficients and a bound on the rest, start with
[series observations](series-observations.md). This also explains when a change
of representation is justified and what to check at a missing Fourier mode.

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
   the entire raw recurrence. Set `data := q.taylor ν hν`. Take a witness of the first result and apply the second
   to that witness. `data.existsUnique_rows_of_returned` transfers uniqueness through both row implications, and `IVP.ivpCoeffs_zero_iff` reads those rows as the anchor and the successor recurrence. `IVP.x_analytic_isBallSolution_of_rows` consumes the raw
   rows and `norm_le_of_mem_closedBall` gives its trajectory bound.
   Compare physical competitors with `IVP.IsBallSolution.eqOn` on the
   original open interval. A competitor needs the initial value and the
   equation, and no bound. Separate analytic results consume the same
   coefficient witness.

Mathematically, at degree `n+1` the full row is
`(n+1) a[n+1] - f(a)[n]`. Its derivative uses only directions of degree
`≤ n` in the second term. This lower-triangular property in degree applies
to coupled polynomial systems as well as scalar ones. It justifies the
forward candidate generator and explains the reciprocal-degree tail. A
chosen approximate inverse can still fail the finite defect check.

## Chebyshev IVPs on a closed interval

Use `RadiiPolynomial.Certification.IVP.Chebyshev` for numerical proposals and validation. Its public imports include `RadiiPolynomial.Certification.IVP.Chebyshev.Proposal`. Import `RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial` for the physical solution. The family declarations below are in `ChebyshevIVP`. The common finite record is `IVP.HeadData`.

### Equation and coefficients

The equation input is the vector field on $[-1,1]$, with its initial value at $-1$. For an autonomous physical equation $y'=F(y)$ on $[a,a+h]$, $h>0$, set $u(t)=y(a+h(t+1)/2)$. The input field is then $f=(h/2)F$, and the original trajectory is $y(s)=u(2(s-a)/h-1)$. This polynomial interface requires the rescaled field and the anchor to have exact rational descriptions. Supply its components as `f : Fin L → MvPolyBridge.CompPoly L` and the anchor as `pQ : Fin L → ℚ`.

For a cutoff `N`, store one rational array `centre i` of length `N+1` for each component. Slot zero is the constant coefficient. Positive slots use the normalization
\[
\bar u_i(t) = a_{i,0}+2\sum_{n=1}^N a_{i,n}T_n(t).
\]
Thus the anchor row uses $T_n(-1)=(-1)^n$. The derivative row at $n>0$ uses $2na_{i,n}$ and field coefficients at $n+1$ and $n-1$. The coefficient state has the maximum over components of the bilateral norm $\sum_{k\in\mathbb Z}|a_k|\nu^{|k|}$. In the one-sided state obtained by zero extension each positive coefficient is counted once. `SnormQ` instead bounds the *symmetrized* centre, which counts the positive coefficients twice.

### Generate or import a finite proposal

Choose a rational weight `νq ≥ 1`. The weighted norms and hence the success of a validation depend on this choice. For each input mode `mn`, `comparisonColumns N f centre l j mn` gives the output modes in component `l` resulting from input component `j`. On the head its entries agree with `compPolyDFQ` and `jacColQ` by `comparisonColumns_getD` and `comparisonColumns_getD_eq_jacColQ`. Use these columns as `DF_col`, supply a rounded version, or import another comparison matrix.

Evaluate `proposeInverse N DF_col` to propose the full coupled return. Its optional `encode : ℚ → ℚ` argument rounds the output entries. For example, with positive denominator `D : ℕ`, the following encoder rounds to the nearest grid point, with ties towards $+\infty$.

```lean
def roundEntry (D : ℕ) (x : ℚ) : ℚ := (((D : ℚ) * x + 1/2).floor : ℚ) / D
-- For the particular N and DF_col already defined in the problem:
-- #eval ChebyshevIVP.proposeInverse N DF_col (roundEntry (2^40))
```

A missing pivot gives `none`. For a singular comparison matrix, a nonzero kernel vector also witnesses a finite defect of norm at least one for every return matrix. Change the comparison head first, for example by reducing its rounding error. For a nonsingular comparison head, use the generated return or supply an independent proposal. On success, store the `some` payload as `packed : Array (Array ℚ)`. For large arrays it is convenient to store integer numerators with one denominator. `columnsOfArray N packed` gives the block columns `A_col`. The outer array indexes input columns, the inner array indexes output rows, and both use `mode + (N+1) * component`. Missing entries read as zero. Check dimensions separately when identifying an external stored matrix. An optional agreement proof can identify `packed` with the generator's output. The validation itself checks the matrices it actually uses, including rounded or independently supplied ones.

Form `q : IVP.HeadData L N` with fields `A_col`, `DF_col`, `abar_Q := centre`, `ν_q := νq`, and `habar_size : ∀ i, (centre i).size = N+1`. The validation uses `[NeZero L]`, a positive real weight `ν : PosReal`, an instance `[Fact (1 ≤ (ν : ℝ))]` and `hν : (ν : ℝ) = (q.ν_q : ℝ)`. For a concrete rational weight, a `noncomputable def` of the positive subtype and a `local instance` proved by `norm_num` suffice. Define `data := ChebyshevIVP.ofHeadData q ν hν` and the real anchor `p := fun i => (pQ i : ℝ)`.

### Compute the head and the bounds

The library can compute the head and all numbers of the next section. `IVP.HeadData.forChebyshev N f centre νq` gives the exact comparison columns and a rounded inverse. It pads a centre row shorter than `N + 1` with zeros and refuses a longer one. `ChebCertQ.ofHead q f pQ Z₀` computes the fields of `ChebCertQ L` and the radius from any head `q` and a bound `Z₀` of its finite defect; `defectCap S q` gives such a bound on the grid $1/S$, and `defectGrid N νq` is a default grid. First check the defect step: `q.ChecksZ₀By slot S Z₀` states that `Z₀` bounds the finite defect. For `Z₀ := defectCap S q`, a positive `S` and a nonnegative weight, `checksZ₀By_defectCap` proves it at the slot `.exactCols`; for your own `Z₀` it is a decision. Then one decision remains, `h : (ChebCertQ.ofHead q f pQ Z₀).Accepts`. For a positive weight, `checksK_ofHead` turns the defect clause and `h` into the premise `ChecksK` of `data.certifyK`, which is stated for a weight of at least one. Acceptance alone is no certificate, because it tests neither the weight nor `Z₀`. Acceptance requires a positive radius, and the computed radius is zero when the residual bound is zero, so a centre that solves the problem exactly is refused. The kernel can decide the acceptance when the return is stored, also with computed comparison columns. The elimination inside `forChebyshev` is expensive in the kernel when the head has a few dozen modes; then store its output as data or use `native_decide`.

### Choose bounds and run the checks

The fields of `budget : ChebCertQ L` are rational. All the diagnostic functions appearing below are computable on the finite data.

| Field | Quantity it bounds or specifies |
|---|---|
| `Y₀` | Maximum weighted ℓ¹ norm of a returned-residual component at the centre, computed per component by `Y₀Q`. |
| `Z₀` | Weighted finite-matrix norm of the signed defect $I-A\,DF$. |
| `R i` | Symmetrized centre norm in component $i$, computed by `SnormQ`. |
| `K` | Maximum of `CompPoly.Chebyshev.derivativeBound (f i) budget.R`. |
| `ε` | Leakage cap from `epsGen` or from the row sums of the component caps below. |
| `Z₁` | Bounds $\varepsilon + \nu_q K/(N+1)$. |
| `C` | Returned primitive operator norm, bounded using `TCnormGen` or its kernel-scale formula `TCnormF`. |
| `B` | Twice the maximum `CompPoly.Chebyshev.derivativeLipschitzBound` on component radii $R_i+2r_0$. |
| `Z₂` | Bounds the product of the preceding operator and derivative caps, $C B$. |
| `r₀` | Positive coefficient radius satisfying $Y_0+(Z_0+Z_1-1)r_0+Z_2r_0^2<0$. |

`budget.Checks q f pQ` is the direct finite condition for `data.certify`. For larger data, use per-block leakage caps `E : Fin L → Fin L → ℚ` and prove `h : budget.ChecksK slot S E q f pQ`. Then

```lean
have cert := data.certifyK f pQ budget E slot S h
```

- For the finite defect, choose `slot : RadiiPolynomial.Certification.Rational.Z₀Slot` and a positive grid denominator `S : ℕ`. The `.exactCols` branch computes each signed defect entry, then rounds its magnitude *up* to the grid $1/S$. Check it via `q.ChecksZ₀ExactCols S budget.Z₀`. The `.grid` branch uses outward grid accumulators. A larger `S` reduces the worst-case allowance per upward rounding. To refine the grid while preserving its earlier grid points, use a multiple of the old denominator. The exact signed defect and either rounded check can have different computation costs. Neither branch requires exact agreement of the comparison columns with the Jacobian.
- For each component pair $(l,j)$, bound `colNormS` by $E_{lj}\nu_q^{m}$ for every input mode from zero through `Mfar N f centre`. This includes individually checked columns beyond the head. For the remaining modes the check is `rowA0Q N q.A_col q.ν_q l j ≤ E l j * q.ν_q ^ (Mfar N f centre + 1)`. The far-column estimate and $\nu_q\ge1$ extend this bound to every higher input mode. Finally check $\sum_j E_{lj}\le\varepsilon$ for each $l$. To *choose* caps, evaluate ratios with `#eval` and round upwards. To *prove* them, use `decide +kernel` on the resulting rational comparisons. For a large head, compute the cutoff first, turn that range into a finite index, and split the check by component pair or groups of columns. This permits a failed block to be diagnosed separately and avoids evaluating a large maximum as one proof.
- If a gate fails, inspect its computed quantity. A coarse return can enlarge the finite defect. Changing the comparison matrix affects both the defect and the head discrepancy in leakage. The far-envelope bound contains $\nu_q^{-(\mathrm{Mfar}+1)}$, while the $K$ contribution to $Z_1$ grows as $\nu_q/(N+1)$. A larger admissible weight therefore need not improve the total bound. Recheck the residual, derivative caps and strict margin with the chosen weight and radius. Exact rational elimination and the later proof of the signed defect can have very different costs.

### Recover and bound the same physical trajectory

The two parts of `cert` give a unique returned zero in the closed coefficient ball and a strict finite defect. Put `b := data.certifiedOneSidedRoot (banachField f) p cert` and `u := x_sol (oneSidedEmbed b.val)`. The subtype gives the stored ball membership `b.property.1` and the vanishing of every raw row. `data.certifiedOneSidedRoot_embed_eq` identifies the zero extension with `cert.1.exists.choose`. `data.oneSided_existsUnique_of_certified` gives uniqueness of the one-sided raw zero on the corresponding ball.

Choose `K_eval : NNReal` and `h_eval` bounding the norm of `l1Chebyshev.evalAtCLM t ht` by `(K_eval : ℝ)` for every `ht : |t| ≤ 1`. The factor two comes from `RadiiPolynomial.l1Chebyshev.norm_evalAtCLM_le` for $1\le\nu$. The factor one comes from `norm_evalAtCLM_le_of_two_le` for $2\le\nu$. This evaluation factor has a different role from the field derivative cap `budget.K`.

- **Error about the numerical centre.** `data.abs_x_sol_sub_centre_le_of_certified (banachField f) p cert ht (h_eval t ht) i` gives $|u_i(t)-\bar u_i(t)|\le K_{\rm eval}\,r_0$. Here $\bar u_i(t)$ is `x_sol data.abar t i`; `data.eval_abar_eq_sum` reads it as the explicit finite T-polynomial in the supplied rational row. By definition `x_sol a t i` is `l1Chebyshev.eval (a i) t`; use `change` when the goal displays the other form.
- **Size and physical uniqueness.** Supply a real trajectory radius `Rtraj` and `hR : (K_eval : ℝ) * (‖data.abar‖ + (budget.r₀ : ℝ)) ≤ Rtraj`. The theorem `data.norm_abar_le_of_checksCentre budget h.centre` bounds the centre norm by `(budget.centreCap : ℝ)`, the maximum of the rational component caps. For rational choices of the evaluation bound and trajectory radius, a rational check $K_{\rm eval}(\mathrm{centreCap}+r_0)\le R_{\rm traj}$ suffices after casting the bounds. For a componentwise absolute bound, `data.abs_eval_le_of_checksCentre` takes the centre check, `ht`, the pointwise evaluator bound `h_eval t ht`, and membership of a state in the certificate ball. It gives $R_i+K_{\rm eval}r_0$; its vector form `data.eval_mem_closedBall_of_checksCentre` uses the common centre cap.

```lean
have physical := data.physical_of_certified f p (R := Rtraj) cert K_eval h_eval hR
```

This proves `IsSolution (IVP.vectorField f) p Rtraj u` and equality on $[-1,1]$ with every competitor. A competitor is continuous there, starts at `p` at $-1$ and has the prescribed right derivative on $[-1,1)$. It needs no bound; `Rtraj` bounds the certified trajectory only. To identify a named physical field with the polynomial syntax, use function and component extensionality and simplify with `IVP.vectorField` and `CompPoly.evalBanach`. For analytic continuation use `ChebyshevIVP.analyticOnNhd_x_sol` with $1<\nu$ in `RadiiPolynomial.Applications.IVP.Chebyshev.Analyticity`.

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

**Bounds used in the proof.** A caller constructing a different validation step
can reuse `v.norm_displacement_le` for the centre, `v.norm_defect_le` for the
signed derivative defect, and `v.norm_step_sub_le` for pairs in the ball.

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
3. For balls, `exists_solution_of_closedBall` derives invariance from bounds $Y≥d(Tc,c)$ and $b≥d(Tx,Tc)$ on the closed ball of radius $r$, with $Y+b≤r$. The selected witness lies in the closed ball of radius $Y+b$, and raw competitors lie in the closed ball of radius $r$. A strict inequality gives open-ball location. If the centre displacement uses the same pairwise estimate, `exists_solution_of_ball_contraction` derives $b=qr$. For a finite product, `box_fixedPoint_of_secants` takes an invariant box, a nonnegative matrix $K$ of pairwise bounds, and an auxiliary positive scaling $η$ with $Kη<η$. The scaling can differ from the box radii. Derivative bounds supply the pairwise estimates through the ball and box producers. For a bounded diagonal quadratic, `quadStep_bounds` in `RadiiPolynomial.Core.Quadratic` derives the centre bound, inwardness, and the pairwise estimate with $q=Z₀+Z₁+Z₂r<1$. The Fourier application also uses $Z₀≤q$ to detect the raw rows. The lower-level `dist_quadStep_le` needs only the estimates for the signed difference.
4. The theorem `dist_center_le_of_fixedPoint` encloses an existing fixed point by $Y/(1-q)$ using only its comparison to the centre with factor $q<1$. A within-derivative bound on the closed ball gives a bound on the segment from its centre to the selected point. Apply `(convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le`; use `dist_eq_norm` to pass the norm inequality to `RadiiPolynomial.dist_center_le_of_fixedPoint`.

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
- For a posteriori errors, `RadiiPolynomial.dist_center_le_of_fixedPoint` in `Core.FixedPoint` is the centre-bound service, and the Fourier quadratic family supplies `Fourier.Quadratic.exists_rawF_enclosure`. The optional Lorenz matrix-injectivity theorem remains separate.
- `Examples.PolynomialChaos.SquareRoot.Radial` moves to `Applications.Algebra.SquareRoot`, with `RadiiPolynomial.SquareRoot.exists_radial_closed`. The Legendre and Laurent instances retain their own norms and observations.

These are migration descriptions, not blanket aliases for former theorem types. Consult the named source and the example's current statement before changing a consumer.


## Worked comparisons

The default build runs `RadiiPolynomialExamples`, including `RadiiPolynomial.Examples.CertificationRoutes`. Import the latter to read comparisons of two encodings, two coefficient bases or two uniqueness regions. An `import RadiiPolynomial` in a new proof loads only the library.

- `RadiiPolynomial.Examples.CertificationRoutes.MeasuredPair` certifies roots for exact and outward-rounded measurements. At a rational singleton, the same proposal also validates the exact equations via `FiniteNewton.existsUnique_rhs`. `MvPolyBridge.CompPoly.SystemSolves.map` carries a real solution to the complex algebra; complex uniqueness uses a separate certificate in the complex ball.
- `RadiiPolynomial.Examples.CertificationRoutes.InverseSeries` checks alternate proposed radii, solves an infinite coefficient equation, and uses the same root for its physical equation and error bound.
- `RadiiPolynomial.Examples.CertificationRoutes.MarkedSquareRoot` decodes a two-mark table into an algebra with overlapping marks. The table supplies multiplication, while its weighted coefficient mass is only an upper bound on the ambient norm.
- `RadiiPolynomial.Examples.CertificationRoutes.RegionalVolterra` validates on a complete invariant set and compares competitors on a larger domain, then returns the integral solution to its differential equation.
- `RadiiPolynomial.Examples.CertificationRoutes.CoupledChebyshev` generates a coupled head from a nonlinear field, rounds both finite matrices, checks the near and far columns, and proves the physical IVP on $[-1,1]$.
- `RadiiPolynomial.Examples.IVP.Rotation.Comparison` compares independently certified Taylor and Chebyshev trajectories in the same physical time. Endpoint continuity extends the comparison to the right endpoint; it does not extend the Taylor differentiation theorem beyond its original domain.
