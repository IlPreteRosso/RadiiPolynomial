History moved out of skills/radii-poly-api-design/SKILL.md on 2026-12-12. The SKILL.md holds the rules in force; nothing here is an instruction.

# Part 1. Passages moved out of the skill text on 2026-12-12 (verbatim, in their original order)

## Preserve Core Boundaries (Certification bullet)

(the former `Tactic` directory is gone)

## Polynomial And Certificate Automation

(`pderiv_simp`: B4/U34; `auto_poly_fderiv` and the reifier: B5; RENAMES.md has no row for either macro)

formerly `data.Checks`; now e.g.

the `f_cpoly_reified` `rfl`
witnesses of Examples 8.1 and 14.2.1 are retired (A29 R-ELAB, executed DELETE).

a bound on `TC`; a bound on the nonlinearity's derivative is not Z₁ (the former `norm_compPolyDerivative_le` is retired, B5 DELETE).

## Example Layers

(The former
`analytic_existsUnique_of_compPoly_of_radii` and `solution_existsUnique_of_compPoly` are gone
from the library; RENAMES.md records no retirement.)

## Project-Specific Lean Practice (section heading)

moved here from the universal set on Codex's review

## ν-free ℚ records

(it replaced `StdIVPDataQ`, `toStdIVPData` and `ofStd`; recorded retrospectively under 2026-12-05)

## Radii-polynomial faces

— it matches the book's constants on 2.4.5/2.4.7/2.4.9, and on 2.4.8 with the exact inverse;

(the former `existenceInterval` exists nowhere live)

## Carriers and polynomials

(Mfar = 82 = 2N + 2 for 14.2.1)

it replaced `ChebyshevIVP.clm_apply_eq_sum` at its callers, RENAMES.md

## Trust policy

Route order (user 2026-11-10):

Measured kernel costs on the pinned toolchain
  (quote a cost only with its route): 0.1–0.2 s per finite-dimensional certificate, 15 s for the L = 2
  Chebyshev set; Example 14.2.1's Checks close with 15 per-conjunct kernel lemmas in ≈ 110–121 s.

at b9d0d68 no shipped file calls a LeanCert tactic (`finsum_bound` appears
  only in comments, grep 2026-12-12).

## Generality and placement

- Evidence: FILTER-20260924/ADHOC_AUDIT.md (the PS bundle was x∗x − c end to end; Core/AffineZ2 served only degree ≤ 2 on one carrier; the Z₀ checkers baked in base 10).

## Effective API (section heading)

consensus with Codex 30bc9849 and the M9 v2 evidence card; Codex review R1 amendments A1–A3 applied

## Keep the current design distinct from archived experiments

`ConvLp` was the scratch
  name of the earlier prototype.

## The one goal and the production gate (ship gate, reach ≠ necessity)

(2026-11-04, Lean lane T8b2 and Codex's Lean proof; flagged important by the user; memory

## Hypothesis minimality in every review

Why (2026-10-19): `lpOneAlgWeightMul` then bundled v(0) = 1 with submultiplicativity although only its
  `NormOneClass` instance used it; four review passes checked fidelity to the source and missed it.

# Part 2. Superseded text of the copy of 2026-11-30, replaced in the review of 2026-12-12 (verbatim)

The replacements are in SKILL.md; the reasons (renames of the library, the TRUST UPDATE of 2026-12-07, the route order of 2026-11-10, the ship-gate refinement of 2026-11-04, moved paths) are in the review ledger of 2026-12-12.

## A reader's entry point (Comparator path)

`verification/comparator/Challenge.lean` (or the example's equivalent Comparator folder),

## Preserve Core Boundaries

  `Certification` and `Tactic` are adapter layers; reusable modules never import `Examples`.

## Polynomial And Certificate Automation

The `compPolyOf%` reification and the polynomial derivative macros (`pderiv_simp`, `auto_poly_fderiv`) are retired (`pderiv_simp`: B4/U34, RENAMES B4; `auto_poly_fderiv` and the reifier: B5);
use `decide +kernel` for exact finite identities where it is cheap and `native_decide` otherwise (accepted in certificates; see the Trust policy below). A certificate closes every bound by ONE call — the family checker (`data.Checks`-style, `decide +kernel`) or a LeanCert tactic (`finsum_bound`, `native_decide`) — chosen by whichever makes the example call simpler (user 2026-10-23); the exact-ℚ bridges of `Certification/Rational/Matrix.lean` are plain soundness lemmas consumed directly, and the tactic-wrapper-over-a-bridge design (`finmatrix_bound`, deleted 2026-10-23) is retired as technical debt.
The current polynomial IVPs keep literal `f_cpoly` definitions. Examples 8.1 and 14.2.1
no longer carry the `f_cpoly_reified` `rfl` witnesses (retired at the API-v2 merge: A29 R-ELAB,
executed DELETE; they sat outside the certificate's dependency path).

Reuse the Taylor `StdIVPData.Z₁_le_of_compPoly` / `Z₂_le_of_compPoly` and Chebyshev
`StdChebIVPData.Z₂_le_of_compPoly_max` faces. Per-example derivative or operator norm bounds

## Example Layers

Supply `f_cpoly`, the initial condition, numerical data and certificate bounds. Use
`StdIVPData.existsUnique_of_compPoly` / `StdChebIVPData.existsUnique_of_compPoly` for
coefficient zeros, Taylor's `analytic_existsUnique_of_compPoly_of_radii`, and Chebyshev's
`solution_existsUnique_of_compPoly` or its contractive/analytic variants for function-space
results. Coefficient faces derive differentiability; function-space faces also derive
evaluation compatibility and the vector-field Lipschitz witness. The radii-based faces
derive the defect bound below one.

## Project-Specific Lean Practice

- **ν-free ℚ records:** `StdIVPDataQ L N` stores `A_col`, `DF_col`, `abar_Q`, `ν_q` and `habar_size`.
  Realize it by `q.toStdIVPData ν hν` with the explicit positive weight and rational bridge. `ofStd`
  forgets the real weight, and realization recovers the original data definitionally; its former named
  round-trip lemma is retired (A29 R-ELAB, executed DELETE). Production retains the per-bound predicates
  and soundness. The generated-only `TaylorCertQ`/`ChecksBy` contract and
  `certified_of_bounds`/`certified_of_checksBy` are staged in

  Prop records (IsUnit A derived by the finite-dim Neumann rung); EI face with `existenceInterval`
  = the anchored order-connected component of {r | radiiPolynomial … r < 0} and `def_2_4_4` as a
  forwarding definition.

  mirrors; `supportBound`/`laurentRadius` give far-column cutoffs (Mfar = 82 = 2N + 2 for 14.2.1);
  `clm_apply_eq_sum` decomposes CLMs on `Fin L → X` into blocks (no Fin-1 collapse).
- **Trust policy (user ruling 2026-09-25/26)**:
  `decide +kernel` is preferred where it is cheap (0.1–0.2 s per finite-dimensional certificate, 15 s
  for the L = 2 Chebyshev set on the pinned toolchain; Example 14.2.1's Checks close with 15
  per-conjunct kernel lemmas in ≈ 110–121 s). `native_decide` is accepted in certificates and
  examples (standard Lean-community practice); LeanCert tactics close through
  `closeBridgeWithVerificationTyped` (its configured kernel/native/auto route), and a
  declaration's actual axioms are read from its `#print axioms` record, not from source hits. Records
  list the inherited `…._native.native_decide.ax_*` axioms as facts; talks and notes carry no
  caveat. New general API-side lemmas prefer kernel-checkable `decide`. Inventory =
  `grep -rn native_decide RadiiPolynomial --include='*.lean'`, never a hand-kept list. The proposed
  FILTER budget (target 60 s, ceiling 300 s per certificate) needs explicit acceptance before it is
  quoted as agreed.
- Toolchain-specific measurements and troubleshooting notes live in
  `FILTER-20260924/LEAN_PRACTICE_DISTILLED.md` §7–§8 with their evidence class; quote them with
  the class, never as laws.

## The one goal and the production gate

- **Ship gate = REACH ∧ MINIMALITY.** A declaration ships only on a justified route to an independently specified example or

  with this section, listing each shipped declaration, instance and hypothesis with (a) the endpoints that reach it (trail census)
  and (b) the hypotheses its proof uses (field-use census). Anything without both answers is PROBE.

  field-use census (campaign tool `API_V2/FIELD_USE_CENSUS/`): per class, which fields each taker's proof reaches. Evidence
  (2026-10-19): the library class `lpOneAlgWeightMul` bundled v(0) = 1 with submultiplicativity although only its `NormOneClass`
  instance used v(0) = 1; four review passes missed it: all checked fidelity to the source, none asked whether the source asks
  for more than the proof uses.

# Part 3. Moved out 2026-12-27 (verbatim)

## ν-free ℚ records

  The earlier generated-only `TaylorCertQ`/`ChecksBy` contract and
  `certified_of_bounds`/`certified_of_checksBy` are staged (not in the library) in
  `exterior/api_v2/probes/records/B4_weight_and_generated_services/staged/U42bGeneratedContract.lean`.

## Two layers

(library) / `lpConvCompat` (scratch WeightedLp prototype)

## Preserve Core Boundaries

Use the shared split-boundary mechanism for return to the IVP.

## Landing protocol

a CLONED generation (an APFS
  clone, `cp -c -R`, of the sources and the build tree, with a manifest of pins and olean hashes; never the live tree)
