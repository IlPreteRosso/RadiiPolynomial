---
name: radii-poly-api-design
description: Design and refactor the RadiiPolynomial Lean API while preserving its mathematical layering, reusable-module boundaries, and compiling examples (project-specific rules; the formalization PROCESS — unit pipeline, worker assignment, peer harnesses, research gaps — is the sibling skill lean-api-design). Use for new formalizations, API extraction, proof cleanup, module moves, typeclass design, polynomial evaluation bridges, IVP or Chebyshev infrastructure, weighted ℓ^p/ℓ² carriers and operator membership, Fourier consumers, and certificate integration.
---

# RadiiPolynomial API Design

Treat the tracked repository copy of this skill as canonical. Keep the installed Claude,
Codex and Antigravity mirrors byte-identical to it (symlinks under `~/.claude/skills/`,
`~/.agents/skills/` and `~/.gemini/antigravity-cli/skills/`). History and evidence of the rules below:
`references/HISTORY.md`.

## Establish Live Context

- Work in the nested Git/Lake checkout. Read its `ARCHITECTURE.md` for current
  module boundaries, import rules, and public facades. Keep the inventory of
  families, routes and example endpoints in `docs/library-guide.md`.
- Read the curated project-memory index identified by `AGENTS.md`, then only relevant notes.
  Verify dated status and declaration names against the live source and pinned Mathlib.
- Inspect Git state and preserve concurrent edits. Keep feasibility investigations in the
  agreed ignored `tmp/` folder until concrete consumers justify promotion within the user's scope.
- Search existing APIs before adding declarations. Consult `docs/reference_book/` when extending
  a book theorem or certificate. Do not commit or push unless asked.

## A reader's entry point to a numerical example

Start each paper-based example with the exact problem the reader should check. In
`verification/comparator/<example path>/Challenge.lean` (e.g. `verification/comparator/Marchal/`),
cite the paper version and theorem/equation/table. State the claim in mathematical language
and as a Lean declaration. Identify the data, norm, normalization, radius and physical
observable where they affect its meaning. A reader should be able to compare this file
with the paper before opening the proof. Keep the challenge's definitions and trusted imports
independent of the solution. A small shared input-only module is appropriate for large data.

Keep the normal example modules and give each a clear role:

- `Numbers.lean` owns the actual numerical input: exact values, or a pinned artifact with a
  reproducible decoder into Lean data. Show how the indices, rounding and scaling denote the
  quantities in the claim. A source hash identifies bytes; a correctness argument identifies
  the mathematical values they represent.
- `Certificate.lean` derives the residual, derivative defect, finite and infinite-tail bounds
  that the chosen theorem consumes. For interval data, verify the enclosures or replay a
  checkable certificate for them. Reading archived upper bounds and checking the final
  radii inequality leaves the operator estimates as premises.
- `Face.lean` applies the validation theorem to obtain existence and the stated uniqueness
  or enclosure. The physical-return module, often `Analytic.lean`, proves the correspondence
  needed for any claim about functions, trajectories, or observations.
- Beside the challenge, `Solution.lean` proves the same reader-facing declaration using the
  implementation. Include the Comparator configuration appropriate to the pinned toolchain
  and one short reader map from the paper locator to the challenge, input, bounds, and
  final theorem. Record the check actually run and its axiom policy. A Lean build/type and
  axiom audit and a successful Comparator run are distinct evidence. Name any permitted
  finite native computation explicitly.

A completed numerical existence example connects **its own data → proved bounds → theorem
→ existence → claimed physical conclusion**. Equivalent proof paths are welcome. Keep a
conditional solver, whole-ball observation or reconstruction that assumes the paper's enclosure
as a labeled intermediate result, with the first open implication named.

## Universal Properties Specify the API

- For a universal construction, expose the induced arrow, its computation on generators,
  and extensionality on generators. Include the converse identifying every eligible arrow
  with its lift; a constructor alone does not express the full specification. For a shipped arrow advertised as
  universal, its computation and uniqueness/converse laws specify the actual canonical service and belong to its
  verified API contract; do not require manufactured proof-term references merely to retain that contract.
  Further faces ship only when they provide a justified endpoint service under the semantic production gate;
  elegance, historical capability, and an unused specialization are not shipping reasons.
- Let the determining data set the parameters and assumptions: indices, weights, fibers,
  scalars, and targets remain general where the proof permits. Pass varying bounds or
  summability witnesses explicitly rather than strengthening typeclasses.
- Explicit-data criterion: if a downstream statement must use a particular bound, radius or rate, expose
  it as a parameter or as data with its specification. Executable certificate inputs belong in a
  computable Type-level representation, with a Prop-valued correctness predicate or soundness theorem
  over that data; an existential proof or noncomputable choice is not an executable witness. Preserve
  qualitative existence interfaces when the consumer needs only existence, and hide implementation
  witnesses that no public specification or computation needs. When a quantitative interface is
  requested, identify whether the witness is already supplied, constructible from the existing
  assumptions, or needs a new mathematical/effectivity hypothesis.
- Use universal properties at design time and ordinary algebra/linear maps at proof time.
  Do not introduce categorical packaging when the existing lift/ext API expresses the result.
- Bridge first: identify the eligible coefficient families, including convergence and closure where needed. Prove one coefficient
  bridge expressing compatibility with the corresponding bundled operation, then derive laws through the bridge and the required
  injectivity/extensionality. Bundle a bijection with the structure proved: additive or linear compatibility gives ≃+ or ≃ₗ;
  a ring or algebra equivalence additionally needs the relevant multiplication, unit and scalar laws. A linear equivalence alone
  supplies no multiplication law. Do not assert a ring structure on all raw functions from a membership-qualified result.
- Soft layout preference: a section's lemmas build up to the instance or consuming declaration that ends it.
- For operators out of ℓ¹_v, reuse the weighted `l1` lift and column-bound APIs: the weighted column criterion is exact analytic
  admissibility. For operators out of ℓ^p_m, 1 ≤ p < ∞, use finite synthesis and its labelled producers with the complete-target
  hypotheses ("Two layers for membership and operators" below). Use algebra lifts for multiplicative evaluation. Pointwise bounds
  can require weaker assumptions than operator norms.

## Use Friction Carefully

Work from a concrete consumer through repeated friction to a reusable bridge and a second
consumer. Classify obligations as equation-specific, representation-specific, or structural.
Keep incidental finite/numeric cleanup in examples; extract reusable mathematics at its owning
layer. Proof ugliness alone does not justify an abstraction. Treat repeated consumer dependence on an internal representation as possible
structural friction: name the stable property needed and its owning layer before proposing an
interface lemma; distinguish this from intended public computation and witness use. Preserve intended mathematics and soundness while adapting essential consumers to the canonical API; existing public names and
representations have no backwards-compatibility veto. Record authorized renames, retirements and added public declarations in `RENAMES.md`.

## What a proof needs before the estimates

Start with the equation, approximation and intended physical conclusion.

- **Frame.** `exists_solution_of_mapsTo` in `Core/FixedPoint` separates the complete invariant set from the
  comparison set. The ball forms are `exists_solution_of_closedBall` and `exists_solution_of_ball_contraction`.
  Record the reported error separately (`dist_center_le_of_fixedPoint`).
- **Selection.** `LocalBranch.select` needs compatible overlapping regions, local room and a locally finite
  closed cover of the parameter set being treated. It selects an isolated graph. For smoothness on a chain of
  panels, `LocalBranch.polygon` needs local solution curves, including at panel endpoints.
- **Detection.** For a bounded injective return use `fixedPoint_injective_iff_zero`. For a square head
  and diagonal tail try `lpOneAlg.BlockReturn.blockCLM_injective_of_defect`. With raw rows, check the coefficient law,
  head defect and off-head symbol required by `WeightedLp.eq_zero_iff_of_coeff_eq_headBlock`.
  Identify which direction is needed on each set.
- **Return.** Carry the same witness through `Fourier.hasDerivAt_realization`,
  `IVP.x_analytic_isBallSolution_of_rows` or `ChebyshevData.physical_of_certified` as applicable.
  For a constant rate `l` and an integrable drive continuous in the interior, `eqOn_duhamel_iff`
  relates the integral formula to the initial value, continuity on the closed interval and
  `x' = f - l • x` in the interior.
- **Uniqueness.** In the autonomous case `eqOn_Icc_of_lipschitzOnWith_nhds` needs local Lipschitz control
  near one solution. It imposes no trajectory ball on the other.

Derive the signed operator to be estimated. A bound can motivate a different operator or representation.
Choose polynomialization, diagonal tails and algebra structure on the state only where justified.

## Preserve Core Boundaries

- Follow `Algebra/Analysis → Core/Operators → Applications → Examples`.
  `Certification` is an adapter layer: it may consume the mathematical layers, which never depend on it;
  reusable modules never import `Examples`.
  Use facades at application boundaries and narrow owning imports inside the library.
- Boundary test: for a proposed module or face, name its coherent mathematical capability and public
  contract, the representation or design choice it hides where applicable, and the consumers/dependencies
  it simplifies. Likely changes in carrier implementation, norm registration, computable-versus-semantic
  representation or checker implementation are useful tests, not the only justification. Keep
  mathematically relevant parameters and trust assumptions visible. A file split alone does not establish
  a new abstraction boundary. A second consumer is useful evidence of reuse, but a concrete first
  application can already justify a boundary when it removes irrelevant dependencies.
- Keep `general_radii_polynomial_theorem` in `RadiiPolynomial.Core` as the basis-independent
  anchor. Application layers should reduce their work to its bounds and hypotheses. The anchor is the route when its hypotheses match. The regional fixed-point theorem (`Core/FixedPoint`), the box-secant theorem (`Core/Box`) and the local quadratic theorem (`Core/Quadratic`) are public routes of their own (agreed between the two seats, 2026-12-12).
- Keep `CompPoly` as the computable certificate representation and `MvPolynomial` as the
  semantic algebraic representation.
- Keep `CompPoly.evalBanach` as the public completed evaluator. Treat lower construction stages
  such as `evalAlg` as implementation bridges unless a genuine consumer requires them.
- Use the `evalBanach`/`toMvPoly` bridge and the universal property of `MvPolynomial` for
  equational statements such as substitution and composition. For a real power series in `l1Weighted ν` and
  a complete normed real algebra with `‖1‖ = 1`, use `l1Weighted.aeval_sub_eq_secant` at `‖x‖ ≤ ν`,
  `‖y‖ < ν`. The order of factors is retained even if `x` and `y` do not commute.
- For regularity statements, induct at the most algebraic suitable layer, normally
  `MvPolynomial.induction_on`, rather than over the larger `CompPoly` syntax.
- Keep power-series evaluation and termwise differentiation in separate modules.
- Keep Taylor and Chebyshev as sibling discretizations. Raw IVP residual coefficients
  remain raw sequences; the preconditioned map `G` is the Banach self-map. Do not invent a
  bounded approximate-inverse map on the unrestricted raw codomain.
- Distinguish bilateral Chebyshev storage from its flip-fixed physical algebra.
  With nonnegative storage, polynomial evaluation uses the symmetric extension `S(a)`
  and differentiation uses `S(h)`, where `(S(a))_k = a_|k|`.
  Chebyshev evaluation is multiplicative on the physical algebra, not arbitrary bilateral data.
- Reuse the generic `CompPoly` AST and semantic evaluator across geometries. Its Nat Cauchy
  coefficient interpreter is Taylor-specific; finite Laurent computation needs support evidence,
  since high Chebyshev modes can contribute to low output modes.
- Use `SystemBlockDiagData.composedApprox` as shared Taylor/Chebyshev operator
  infrastructure.
- Reuse the Chebyshev `G = constG + TA(a) + TC(φ(a))` decomposition and derivative bridge.
  Return to the IVP by each family's `solves_ODE_of_F_zero` (`Applications/IVP/{Taylor,Chebyshev}/Trajectory`); the
  shared `IVP.SplitBoundary` is staged.
- Residual correction is staged (not in the library; formerly `Certification/Residual`; staged records: `exterior/api_v2/probes/records/B5_universal_api_retirement/staged/B5RecordResidualP1.lean`, `exterior/api_v2/probes/records/B5_universal_api_retirement/staged/B5RecordResidualP2.lean`): a residual norm bound below one
  gives the matching one-sided inverse, including in noncommutative rings. Finite-support completeness
  does not by itself provide rational candidates or an effective search. Spectral
  classification is separate from these certificate consumers. In `Core/Theorem`, `‖I - A D‖ ≤ q` implies
  `(1 - q) ‖v‖ ≤ ‖A (D v)‖` (`one_sub_mul_norm_le_of_norm_id_sub_comp_le`). With `D` invertible,
  `q < 1` and `‖A‖ ≤ a`, `norm_inverse_le_of_norm_id_sub_comp_le` gives `‖D⁻¹‖ ≤ a / (1 - q)`.
- The shared character topology `Gelfand.pointwiseTopology` and the spectrum modules that specialized it through local
  instances are staged (not in the library; staged record: `exterior/api_v2/probes/records/B5_universal_api_retirement/staged/B5Records/Spectra/CharacterTopology.lean`);
  do not install a global topology on the character types.
- Keep the external LeanCert package as a dependency. A file that calls it imports the
  LeanCert module it uses, never the umbrella `LeanCert`; never copy LeanCert into this repository.

## Typeclasses And Mathlib Alignment

Separate positivity, submultiplicativity and unit normalization (`PosWeight`, `SubMulWeightBase`, `NormalizedWeight`); keep any extraction lower bound explicit.
Use `lpOneAlgConvCompat` for alternative convolution-summability witnesses behind one ring
instance. Follow pinned Mathlib conventions; use `@[to_additive]` for faithful translations,
protecting fiber/scalar parameters with `dont_translate` where needed.

## Polynomial And Certificate Automation

The `compPolyOf%` reification and the polynomial derivative macros (`pderiv_simp`, `auto_poly_fderiv`) are retired.
Close exact finite identities by an exact decision (`decide +kernel` or `native_decide`), chosen by the one-call rule below; the route order for numerical clauses is in the Trust policy below. A certificate closes every bound by ONE call — the family checker (e.g. `TaylorCertQ.Checks`, `ChebCertQ.ChecksK`; `decide +kernel`) or a LeanCert tactic (`finsum_bound`, `native_decide`) — chosen by whichever makes the example call simpler (user 2026-10-23); the exact-ℚ bridges of `Certification/Rational/Matrix.lean` are plain soundness lemmas consumed directly, and the tactic-wrapper-over-a-bridge design (`finmatrix_bound`, deleted 2026-10-23) is retired as technical debt. ONE call stays the design goal for the example's face (user 2026-12-12). A split or conjoined check is allowed when it proves the same predicate and the single call would be too expensive (user 2026-12-12).
The current polynomial IVPs keep literal `f_cpoly` definitions.

If automation cannot cross a representation boundary, add a reusable correctness bridge at
the owning layer. Do not expose internal representations merely to make a certificate reduce.

Use `CompPoly.normBound`, `lipschitzBound`, and `derivativeBound` and their Taylor/Chebyshev
faces for syntax-derived constants. These proofs follow the computable syntax; semantic
calculus still belongs at the `MvPolynomial` layer. The constants use triangle inequalities:
keep exact-arithmetic bounds when evaluated coefficients cancel, as in Example 8.1's Z₁.
Radius-independent second-derivative bounds concern syntactically quadratic expressions;
algebraic cancellation to a quadratic polynomial does not make its syntactic bound quadratic.

Reuse the Taylor `TaylorData.Z₁_le_exact_of_compPoly` / `Z₂_le_of_compPoly` and Chebyshev
`ChebyshevData.Z₂_le_of_compPoly_max` faces. Per-example derivative or operator norm bounds
remain inputs where needed. Chebyshev still needs its full Z₁ column/leakage calculation and
a bound on `TC`; a bound on the nonlinearity's derivative is not Z₁.

## Example Layers

For a new IVP, follow the Taylor or Chebyshev route of the public caller guide `docs/new-problem.md`
(imports, checks, physical return); its section "Migration from the previous routes" names the retired
records (`StdIVPData`, `StdIVPDataQ`, `StdChebIVPData`). Both families share `IVP.HeadData`; each keeps its
own residual, tail checks and physical return.

For polynomial IVPs use `Numbers → Algebra → Certificate → Analytic → Analyticity`
where applicable: data, equation-specific structure, bounds, function-space existence and
uniqueness, then proved analyticity. Keep complex-time results in their own layer.
Examples 7.7 and 2.4.5 have their own problem-specific routes; do not force them into the
polynomial IVP interface. Claim analyticity only when the theorem proves it.

Supply `f_cpoly`, the initial condition, numerical data (`IVP.HeadData`) and certificate bounds.
Coefficient zeros: the certificate faces `TaylorCertQ.certify` (Examples 8.1, 8.3; zero plus
raw-row equivalence) and `ChebyshevData.certifyK` (Example 14.2.1; zero plus the finite defect
bound below one), or the coefficient faces `TaylorData.existsUnique_of_compPoly` /
`ChebyshevData.existsUnique_of_compPoly`. Function-space results: Taylor
`IVP.x_analytic_isBallSolution_of_rows` with `IsBallSolution.eqOn` (Examples 8.1, 8.3), a returned
zero giving the rows by `TaylorData.ivpCoeffs_zero_of_G_zero`; Chebyshev `ChebyshevData.physical_of_certified`
(Example 14.2.1). Both compare with every solution of the same initial value on the interval;
the competitor needs no trajectory ball. Coefficient faces derive differentiability; function-space faces also derive
evaluation compatibility and the vector-field Lipschitz witness.

Both geometries use `IVP.vectorField f_cpoly` for the real vector field and their respective
`banachField f_cpoly` for the coefficient nonlinearity. Retain per-example aliases and
explicit derivative formulas when certificate consumers need them, as in the Taylor examples.
Use `x₀` for Taylor initial data at time zero and `p₀` for Chebyshev initial data at
time minus one. Keep the numerical pipeline radius `r_minus` distinct from theorem
parameter `r₀`.
Use `f` for the vector field and `F` for the coefficient operator in new interfaces.

## Verification

Check focused targets while iterating; after changing reusable production modules or imports,
run `lake build` from the nested checkout, including all production examples (the default targets are
`RadiiPolynomial` and `RadiiPolynomialExamples`; `RadiiPolynomial.Examples.Literature` and
`RadiiPolynomial.Examples.SupplementaryChecks` are separate targets, `ARCHITECTURE.md`). Include those two targets where a change affects them or an all-examples gate asks for them, and name exactly the set built in the record. No existing gate changes its scope (agreed between the two seats, 2026-12-12). Reject new
`sorry`/`admit`, forbidden upward imports, and project-local warnings.
When rewiring certificates, compare final theorem axiom sets; a separate finite audit
does not enter a theorem's trust surface merely because its module is imported.

For isolated experiments, compile their dependency chain and audit theorem axioms; distinguish
experimental conclusions from production results. Documentation-only edits need their own
validation, not a Lean rebuild.

## Process

The formalization process (unit pipeline, worker assignment, peer harnesses,
research-level gaps) is the sibling skill `lean-api-design`; load both for formalization work. Handoff and re-entry (research
compass, proportional re-entry check, scoped readback, PROPOSAL labels): `lean-api-design` §Handoff and re-entry.

## Project-Specific Lean Practice (2026-09-24, from the FILTER rounds)

- **ν-free ℚ records:** `IVP.HeadData L N` stores `A_col`, `DF_col`, `abar_Q`, `ν_q` and `habar_size`;
  `HeadData.AtWeight ν L N`
  adds `hν : (ν : ℝ) = (ν_q : ℝ)`. Realize it at an explicit positive weight by `q.taylor ν hν`
  (`TaylorData ν L N`) or `ChebyshevIVP.ofHeadData q ν hν` (`ChebyshevData ν L N`). Production retains
  the per-bound predicates and soundness (`ChecksY₀`/`Y₀_sound`, `ChecksZ₀By`, `ChecksZ₁ker`/`Z₁ker_sound`,
  `ChecksZ₂`/`Z₂_sound`) and the checked plan `IVP.TaylorCertQ` (`TaylorCertQ.Checks`, `TaylorCertQ.certify`).
- **Radii-polynomial faces**: `_of_le` override slot per bound; `anchoredBound c ρ p` (product rule
  Aₚ|q(c)| + |p(c)|A_q + AₚA_qρ) for Z₂;
  three-layer local theorem (local fixed point → single-Z zero theorem → four-bound corollary; the
  four-bound layer cannot serve a single-Z statement: f(x) = x − (0.4/π) sin(πx)); Z = Z₀ + Z₂(r₀)r₀
  for the direct-Jacobian form vs Z₀ + Z₁ + Z₂(r₀)r₀ for four bounds; `Enclosure`/`PairEnclosure` (the latter staged, staged record: `exterior/api_v2/probes/records/B5_universal_api_retirement/staged/B5RecordRadiiIntervals.lean`)
  Prop records (IsUnit A derived by the finite-dim Neumann rung); EI face: ReferenceBook `def_2_4_4`
  (`ReferenceBook/Ch02/Sec4.lean`) is defined directly as the order-connected component at r₀ of
  {r | radiiPolynomial … r < 0}, with no library face.
- **Carriers and polynomials**: `FνN` (a `def` synonym of Fin (N+1) → ℝ with `inferInstanceAs`
  algebra and the weighted norm |x₀| + 2Σ|x_k|ν^k), `ιN` isometry into `symmetricSubalgebra ν`, `πN`
  contraction with ‖πN‖ = 1; multiply in Aν BEFORE projecting (πN is not an algebra hom);
  `evalBanach = aeval ∘ toMvPoly` gives Df from `pderiv`; "cast commutes with evaluation" gives ℚ
  mirrors; `supportBound`/`laurentRadius` give far-column cutoffs;
  Mathlib's `ContinuousLinearMap.sum_comp_single` decomposes CLMs on `Fin L → X` into blocks (no Fin-1
  collapse).
- **Trust policy (user rulings 2026-09-25/26, 2026-09-30, 2026-10-23, 2026-11-10; TRUST UPDATE 2026-12-07;
  home: memory `feedback_certificate_route_simplicity`)**:
  `native_decide` is accepted in certificates and examples, i.e. numerical / finite-computation faces
  (user 2026-09-30, verbatim: "Oh yes native_decide is totally fine for numerical. Avoid for agents' bounded
  algebraic proofs"); agents' bounded algebraic/structural units keep kernel-only validation.
  TRUST UPDATE (user 2026-12-07, verbatim: "idk just that I'm ok with native_decide, the community seems to
  favor *standard three axioms*."): the rulings stand, but never call `native_decide` standard Lean-community
  practice. The community's bar is `#print axioms` = `propext`, `Classical.choice`, `Quot.sound` (Mathlib does
  not accept `native_decide`); state each end theorem's axiom profile as its trust level (standard three, or
  standard three plus native axioms); in design the standard-axiom route is a goal weighed with its measured cost.
  Route order (after the user's words of 2026-11-10, verbatim: "yah this is what happens if not LeanCert"; the
  order is the coordinator's reading recorded in that memory file): a brief for a numerical clause names the compiled
  route (LeanCert, `native_decide`, `finsum_bound`) FIRST and `decide +kernel` as the backup; never write
  "`decide +kernel` where it terminates, otherwise `native_decide`" for numerical data. Quote a measured checking
  cost only with its route. Every record reports the actual per-declaration axioms and ties each measured
  cost to its case and route (user 2026-12-12).
  LeanCert tactics close through `closeBridgeWithVerificationTyped` (its configured kernel/native/auto route,
  `set_option leancert.trust`; which shipped files call a LeanCert tactic: the memory file). A
  declaration's actual axioms are read from its `#print axioms` record, not from source hits. Records
  list the inherited `…._native.native_decide.ax_*` axioms as facts; talks and notes carry no
  caveat. New general API-side lemmas prefer kernel-checkable `decide`. Inventory =
  `grep -rn native_decide RadiiPolynomial --include='*.lean'`, never a hand-kept list. The proposed
  FILTER budget (target 60 s, ceiling 300 s per certificate) needs explicit acceptance before it is
  quoted as agreed.
- Toolchain-specific measurements and troubleshooting notes live in
  `FILTER-20260924/LEAN_PRACTICE_DISTILLED.md` §7–§8 (folder under `ReferenceBook/ledger/bus/claude_units/`,
  the ReferenceBook package beside the outer project) with their evidence class; quote them with
  the class and the pin of their date, never as laws.

### Generality and placement (user rulings 2026-09-25, D145/D146)

- **Family.** A family is a class of problems or discretizations sharing mathematical assumptions and interfaces (polynomial systems; Taylor polynomial equations, Taylor IVPs, Chebyshev IVPs; the ℓ¹, ℓ² and ℓ^p sequence-space and operator families — nothing equation-specific in a family module); its reusable statements quantify over the family's varying data rather than fix one example.
- **Generalize before a filter or landing decision.** Audit every API-side candidate for ad-hocness: a fixed number where a parameter belongs (dimension, degree, truncation N, weight ν, grid base, tolerance) or a particular algebraic expression form (x² − c, Fisher u − u², a cube-only face, a degree-2-only Z₂). A general `CompPoly` of any degree and any `L` is NOT particular; fixed numbers inside an example instance are fine. Write the general form as an experiment first; the decision waits for it and is the ship gate's (§The one goal and the production gate): generalizing removes fixed numbers and particular forms from a face an endpoint reaches; it is never a shipping reason by itself, and a general form with no endpoint stays a probe.
- **Placement rule.** An inherited or example-level ad hoc helper is either generalized to its family and placed in the family module (`Applications/<family>`, `Certification/<family>`; these are family-level reusable modules, not example-adjacent), or, while still specific to one example, kept in that example's directory under `Examples/`; it is never left in the API core (`Core/`, `Algebra/`, `Analysis/`, `Operators/` general modules) while ad hoc. A helper that generalizes past the family (family-neutral) may enter the core once an endpoint reaches it; anything in the core is general over the family-neutral engine. Every new helper carries a placement statement (target module + why); consumers of an inherited helper are listed by grep in a migration table (generalize in place | move beside consumers | move into the example | delete after migration).

## Effective API — measured definition (2026-10-18, from the ℓ^p campaign; user-prompted; consensus with Codex)

- **Consumers supply the mathematical data and hypotheses they own.** They choose the equation, spaces and weights, candidate,
  finite data and verifiable inequalities. The API supplies representation coherence, bounded extensions, coefficient transport
  and operator assembly from those declared choices and hypotheses. Production certificates and book chapters demonstrate the abstraction. Record local instances, `haveI`/`letI`,
  `inferInstanceAs` and named-argument pins (`(p := …)`, `(𝕜 := …)`, `(E := …)`, `(ν := …)`) as source signals; classify each as
  mathematical input, representation/coherence work, or avoidable inference scaffolding, and reduce the latter two at fixed
  endpoints without hiding meaningful choices (source-signal counts, e.g. `measure.py` v1.1, are a comparison column; the
  consumer burden of record is h, §The effective-abstraction loop). Use typeclasses for coherent
  structural facts; keep varying bounds, radii and certificates explicit (the skill's explicit-data rule). A `Fact` whose parameter
  is absent from the conclusion is legal; recovering that parameter is the inference problem. Select `Fact`, `outParam` or
  `semiOutParam` only after checking which parameters are determined, how synthesis finds them, and whether competing instances
  preserve the intended semantics (X1b's scratch-prototype `HasRowBound` semiOutParam class is one such check, not a universal cure).
- **Same-endpoint comparisons only.** Before/after claims compare the same fully elaborated theorem, norm convention, equation, data and radius, with reusable-API cost and
  consumer cost in separate columns; a matched problem in another norm is an analogue, labelled as such. Report per final theorem: the obligations the caller discharges
  (interface arity, not "effort"), bound quality (constants, radius, margin, checker time) and the axiom set (a file's union is not the theorem's).
- **Instructive vs decorative abstraction is a reviewed card, not a score.** Six fields: pinned scope; observed reach from endpoint families with witness paths (unreached in
  scope ≠ useless as mathematics, but an unreached face does not ship and keeps a probe record); the exact mathematical service checked
  against types; caller evidence (h before/after, §The effective-abstraction loop), including a bounded same-endpoint
  replacement trial when claiming savings or resolving disputed replacement value; explanation evidence as a
  separate claim; cost and one disposition (for a reached face: retain / retain provisionally with a named check / simplify or merge after a
  replacement review / investigate; for an unreached face: to probe, not shipped). One concrete
  application can justify a boundary. Dependency trails are descriptive card inputs (reach with witness paths, short direct dependents, construction sites), never utility verdicts by themselves; reach is necessary for shipping, not sufficient
  (§The one goal and the production gate); module placement follows the module rule below.
- **Prospective guard for a new layer** (class, structure, wrapper, categorical packaging): name the independently specified consumer endpoint it supplies; the actual map,
  identity or hypothesis its boundary hides; what the existing simpler route fails to provide or makes the caller repeat; the bounded experiment that would show or falsify
  the benefit. Without an endpoint and a bounded experiment, keep the work exploratory in scratch or a probe, make no utility or promotion claim,
  and do not ship it in the API. Compare the existing route before proposing an abstraction. Give the source or
  inspiration for substantial definitions and lemmas, with the hypotheses, conventions and any local changes.
  Distinguish a space from its generators. Check preservation and norm on a fixed subspace.
- **Module placement and consumption.** Consumption is reach from a named production certification pipeline or book chapter,
  directly or transitively, including actual instance use and simp lemmas that fire; imports and file proximity alone do not count.
  Create shipped API modules only where those consumers need them; each shipped declaration passes the ship gate (§The one goal
  and the production gate). A construction calling another unconsumed construction is not
  itself an end-consumer trail. Preserve the weakest valid hypotheses and generic parameters of canonical declarations on a real
  trail. For a reached non-canonical face, demonstrate its canonical replacement at the same endpoint, migrate the consumers and
  retire by capability inventory. Old names, representations and module layout have no backwards-compatibility veto; no compatibility
  aliases. Work with only a prospective consumer remains exploratory outside the shipped API.
- **Two layers for membership and operators.** Separate the admissibility predicate a construction consumes from the sufficient
  ways of proving it, and keep ambient structures (field, frame, normed-space data) and completeness/range hypotheses explicit.
  Algebras: `lpOneAlgConvCompat` is the additional admissibility premise behind one ring instance, not a
  replacement for the algebraic data. Framed ℓ^p operators with 1 ≤ p < ∞ and a complete target: a nonnegative finite-synthesis
  bound on the span of the atoms characterizes the unique bounded extension. At p = ∞ the atoms determine only their closed span;
  the absolute-row realization is a separate interface. Producers may combine finite numerical witnesses (row bounds, rational
  Schur sums, an LDLᵀ witness at p = 2) with proved support, tail, summability and geometry facts; the ℓ¹ column criterion is the
  exact analytic admissibility condition, not a general finite decision procedure (an infinite column family is not a finite
  check). Label each producer exact/sufficient and implemented/reviewed/proposed; a two-circle or PSD route named here is not
  thereby available. Scope operator claims to the scalars, weights, target and geometry actually proved. For p = 2 over ℝ or ℂ and a Hilbert
  target H, the finite-synthesis condition for atom images y_j is equivalent to
  Σ_{j∈s}|⟪y_j,h⟫|²/m_j² ≤ C²‖h‖² for every finite s and h : H (m_j > 0, C ≥ 0).
  This Bessel characterization is mathematical; its named general Lean interface is currently deferred. Producers include Schur
  bounds with test-vector hypotheses, finite weighted Gram/PSD witnesses (the current rational LDLᵀ producer is real), exact
  diagonals, module estimates, compatible block-diagonal head⊕tail max bounds and direct composite bounds. Schur is sufficient,
  never the characterization. Exact norm, upper enclosure and attainment are distinct claims. The convolution product
  is uniform over 1 ≤ p ≤ ∞ under an explicit row bound (`RowBound m q K` on the ratio rows, q the Hölder conjugate of p), not
  for arbitrary weights: `WeightedLp/Convolution` ships the bounded bilinear `convCLM h` with ‖convCLM h‖ ≤ K, and
  `WeightedLp/ConvolutionAlgebra` ships the separate renormed algebra `ConvolutionAlgebra E p h` (a ring at every 1 ≤ p ≤ ∞). The
  library exposes convolution on the physical space `WeightedLp` through `convCLM h`. At p = ∞, Mathlib can also supply
  pointwise multiplication when the fibres admit it.
- Retirement of an API follows a capability inventory (what each consumer takes from it), never constant agreement alone, and never
  with compatibility aliases.
- **Three objects, kept distinct.** The coefficient algebra ℓ¹_v of a positive submultiplicative weight (the literature's Beurling weight; name the two conditions, not the person — they are all the algebra uses, and v(0) = 1 is only the unit-norm normalization), the state space ℓ^p_m and its represented convolution
  operators have different roles. For eligible scalar/frame/index structures, positive weights and 1 ≤ p ≤ ∞, moderation
  m(j+l) ≤ C v(l)m(j) gives a bounded ℓ¹_v action with its explicit constant; the algebra's hypotheses and convolution/unit
  relations also enter the representation laws. The linear ℓ¹ lift is characterized by weighted atom bounds; its algebra lift
  additionally verifies the multiplicative and unit relations. The represented image is one operator class, alongside diagonals,
  projections, finite heads and composites; do not assume it is closed in operator norm. Bilateral geometric X₂, with
  m_n = ν^|n| and ν ≥ 1, has no bounded convolution self-product in general; the bounded product X₂×X₂→Y instead takes values
  in the corresponding weighted ℓ∞ coefficient carrier. This gives neither carrier an algebra structure. An admissible ambient
  algebra with multiplication bound κ supports polynomial evaluation; it is one route, not a necessity for every smoothed cubic.
  Keep κ₀ as consumer-side data/hypotheses, separate from the algebra and operator representation.
- **Symbols.** m is the positive amplitude weight (‖x‖² = Σ|x_n|²m_n² at p = 2); ω = m² is the mass weight in this convention
  (use another symbol for a codomain weight; book ch10 uses ϖ). v is the positive submultiplicative weight of ℓ¹_v, w the Lean carrier weight and ν the
  geometric base. Name new weight hypotheses by content; a literature label adds no extra mathematical condition
  (§The one goal and the production gate). κ denotes a multiplication-bound witness, not automatically the optimal
  constant. If Σ1/ω is finite, its
  nonnegative square root may be defined as κ₀; a supplied K₀ ≥ 0 generally witnesses Σ1/ω ≤ K₀², not equality.
  `psi1 N` = ψ₁(N+1) = Σ_{k>N}k⁻².
- **Keep the current design distinct from archived experiments.** Consult the project's live research compass and capability
  inventory for current endpoints and retired routes; historical notes do not revive them. The shipped convolution realization
  is the one-field structure `ConvolutionAlgebra E p h` over a row bound (`WeightedLp/ConvolutionAlgebra`): its instances are
  built on the structure itself, its norm is K‖·‖, and `toRing h` carries `convCLM h` to the multiplication;
  for a commutative index monoid, `WeightedLp/Polynomial` computes coefficients of polynomial values in the
  algebra (`coeff_evalBanach`) and transports the Jacobian back to the physical space (`jacX`). Keep residual codomains at their specified raw or
  bundled boundary; do not infer closure from formal coefficient expressions. Automation handles are opt-in, not default global
  `grind` attributes.

## The one goal and the production gate (user rulings 2026-10-19, from the ℓ^p campaign)

User rulings (2026-10-19), verbatim: "what we should *present* and *ship with API* is the, even though we looked at many possible abstraction, minimal effective abstraction and its consumer as examples." and "what remains from these should be the ones distilled by our philosophy of effective abstraction. Only this together with its consumer goes into the API."

The user's governing statement, which followed them (2026-10-19), verbatim: "This is the ultimate goal, all the explorations and probing all serve this one goal. Don't go astray when doing the span out. No matter what, when we are deciding something that goes into production, we need to ask clearly, is this effective, or decorative. Spanning out is very helpful and even essential as a process, but it is never the target."

- **Ship gate = REACH ∧ MINIMALITY ∧ hypothesis-free control.** A declaration ships only on a justified route to an independently specified example or
  book endpoint, with no avoidable mathematical hypothesis in its public face within the fixed frame. Record actual use
  (direct, transitive, instance or simp) and the map, identity or obligation the abstraction supplies or removes. Reach alone
  does not justify an extra wrapper. Field-use counts are diagnostic, not a proof of necessity or minimality: inspect source
  and full types, and use a weakening trial or separating model where disputed. A missing projection can hide recursor,
  opaque or definitional use. Keep coherent ambient structures required by the frame; do not split every class merely
  because one proof projects fewer fields. "Retained for capability" is not a shipping reason; probes keep the record.
  Reach ≠ necessity (2026-11-04; flagged important by the user; memory
  `feedback_user_top_priority_20261018`): the gate also asks for a hypothesis-free control at the endpoint —
  drop the hypothesis and see whether the endpoint survives (decisive-hypothesis control, P6's weakening test).
- **Evidence for a proposal.** Give the statement as a formula with hypotheses. Explain how the compiled result removes recurring
  proof work, makes a proof possible or decides how a proof is chosen. Keep adverse results. The production gate and
  separate release instructions still apply.
- **Unit briefs open with "EFFECTIVE or DECORATIVE?".** Every brief for a unit that touches production (the library) opens
  with this section, listing each shipped declaration, instance and hypothesis with (a) the endpoints that reach it (trail census)
  and (b) the hypotheses its proof uses (field-use census), plus the hypothesis-free control above. Anything
  without these answers is PROBE.
- **Names by content.** Name new weight hypotheses by their mathematical content: "positive submultiplicative weight";
  a literature label such as "Beurling weight" adds no extra condition and belongs, if useful, in a remark. This does not
  rename established ambient structures or Mathlib interfaces, or remove proper source attribution.
- **Hypothesis minimality in every review.** Every review and checker carries a HYPOTHESIS-MINIMALITY item: does the proof use each
  hypothesis and class field the declaration carries? Fidelity to the source does not answer it. The mechanical tool is the
  field-use census (campaign tool, now
  `exterior/archive/campaigns_2026/lp_api_campaign_20261017_stages/API_V2/FIELD_USE_CENSUS/`): per class, which fields each
  taker's proof reaches. Why (2026-10-19): four review passes checked only fidelity to the source and missed a class field
  that only one instance used.

## The effective-abstraction loop (user framing 2026-10-19, A5; the landing protocol of the ℓ^p merge, wave 2)

- **FRAME → END → PATH → MEASURE → EXTRACT → SHIP.** FRAME: fix the family of questions and what is OUT (§Generality and
  placement). END: name the independently specified end consumer that measures the API. PATH: assemble its proof from API faces;
  routes are compared at that same endpoint (§Effective API). MEASURE: the consumer's burden is the artifact-level hint count h of
  the skill `lean-hint-count` (definition v1.9, frozen; normative there, not restated here): one fixed-definition observation of
  burden, never a ranking; classify each measured object by kind (§Effective API, first bullet). EXTRACT: the API face that absorbs
  those objects, through the prospective guard and the six-field card. SHIP: the ship gate (§The one goal and the production gate),
  landed by the protocol below.
- **h replaces reading counts.** A comparison reports h before/after at the same endpoint; a new endpoint has before = N/A.
  Reading counts and source-signal counts are a comparison column, never the number. Match versions and controls.
  Charge specialized helpers by content wherever placed. List shared support separately. Mark unavailable h as unmeasured.
  A zero can miss local work. For Mathlib-only comparisons count both sources under one rule, common lemmas once.
- **Landing protocol, per batch.** Freeze (a MANIFEST of every pin) → ONE independent review at the manifest hash
  (isolated copy if required, source and log review distinguished from independent replay) → every
  preserved endpoint's full type and axioms identical BEFORE/AFTER → the endpoint census preserved (no root lost; a rename has
  its `RENAMES.md` row). For an explicitly authorized new or changed endpoint, record the intended delta and verify its full type
  and axioms. A new endpoint has before = N/A. If staging is authorized after acceptance, stage only the
  reviewed paths and check that their contents still match. Verify the landed result and rebuild main after landing.
