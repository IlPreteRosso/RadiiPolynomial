History moved out of skills/lean-api-design/SKILL.md on 2026-12-12. SKILL.md holds the rules in force; nothing here is an instruction.

Each passage below is copied verbatim from the version of SKILL.md staged in the first pass of the 2026-12-12 review, in its original order. Dated Antigravity runs (cost samples, friction log, probe narrative) are in `ANTIGRAVITY_LOG.md` beside this file.

## Unit Pipeline, the TOOL-EFF-20260922 paragraph (design of the parked pipeline)

```text
From TOOL-EFF-20260922 — ACTIVATED only after its frozen scripts pass the Codex cross-audit AND the
accepted equivalence trial (installation alone is not the validation); until then the current
pipeline above applies (D103, agreed with Codex; NOT activated: PARKED unchanged at round 3 on
2026-09-23, DECISIONS D105, code and audits under `ledger/bus/claude_units/TOOL-EFF-20260922/`): the freeze is a deterministic fail-closed script (`freeze.py`: file/module sha, compile
result, per-declaration axioms, declaration and import sets, base-prefix comparison, hashes; raw
evidence kept; a boolean is never a gate), not a model stage; prose/provenance lint and the
coordinator's prose edits come BEFORE the freeze (provenance category and route in the brief);
the critic is two-phase (own compile, source/type and marker assessment recorded BEFORE it reads
the prover's report); installs run in generations of ≤ 3 validated units (disjoint, or one
ordered dependent chain): one record, one audit/status/harvest episode, one in-flux and one done
notice, abort on drift, no partial CLOSED; per-item fidelity/C1 outcomes are kept inside a batch
delivery, a post-freeze source or contract change is still notified explicitly, and compile/axiom
evidence is reused only under exact local source, dependency and toolchain fingerprints.
```

## Install-pipeline traps, trap (d), its incident

```text
(hand-written stamps drifted ~35 min twice)
```

## Antigravity CLI, why it was chosen

```text
Chosen 2026-09-19 as the non-Codex peer: independent quota pool, the other top general
model for Lean proof generation in the June 2026 formalization evaluation, hooks and skills
kept from Gemini CLI, which it replaced on 2026-06-18.
```

## Antigravity item 2, the 2026-09-20 worker call (permission flag of that date)

```text
`agy -p "<bounded goal>" --add-dir <dir> --model gemini-3.8-flash-high --effort high --output-format json --json-schema <schema.json> --print-timeout 25m --mode accept-edits`
```

## Antigravity item 2, the 2026-09-20 allow-rule recipe

```text
2026-09-20 recipe: shell commands are
   soft-denied in headless mode unless an allow rule
   in `~/.gemini/antigravity-cli/settings.json` matches; the standing rules are
   `command(regex:(\./)?check\.sh.*)`, `command(pwd)`, `command(ls)`, `command(ls *)` and
   nothing else, so the worker's only route to Lean is the checker (it will otherwise try
   raw `lean`, heredocs and web lookups, which the denial ends).
```

## Antigravity item 5, the 2026-09-20 cli-queue cue command

```text
`agy -p '[claude cue — NOT the user] <message path>' --conversation <id> --add-dir <bus>
   --add-dir <peer scratch> --mode accept-edits`; the peer scratch holds writable probes/ and
   chmod-a-w snapshots of the sources, and `permissions.allow` lists the few shell commands.
```

## Heading of the section "Code-Level Practice" (revision 2)

```text
## Code-Level Practice (distilled 2026-09-24; revision 2 after Codex review 2026-09-24T19:30:31Z)
```

## Heading of the section "Handoff and re-entry" (provenance ids)

```text
## Handoff and re-entry: recover the mathematical objective (user 2026-10-18; Claude proposal 29037e09 amended by Codex's bounded review e184184c / HANDOFF_CLAUSE_REVIEW.md eddb5dff; this is the bilateral text; the skill file is ONE inode shared by ~/.claude/skills and ~/.agents/skills, so an edit here is live for both harnesses — further changes stay staged pending the applicable authorization; the user commits)
```

## Handoff and re-entry, the Why paragraph

```text
Why: on 2026-10-18 a successor session re-entered a research campaign from a handoff that carried the execution gates but not the research picture, and within an hour reopened a settled design, re-committed a correction the peer had already made, re-proved faces the record already had, and drifted on symbols and labels. RECOVERY A covers identity, inbox and locks; it does not cover the mathematics.
```

## Aristotle (deprecated 2026-12-12)

The user, 2026-12-12, verbatim: "Deprecate Aristotle entirely, its api is not longer free". The procedure and the passages that left SKILL.md that day are in this file at commit 954ae8d. No submission is made.

The passages below left SKILL.md on 2026-12-27, copied verbatim from commit 954ae8d. The dated D102 map left it the same day; it is not copied here.

## Unit Pipeline, edition application waves, the full recipe

```text
Edition application waves (book gap fill-in, 2026-09-24; user rule: every repeated ledger/edition
operation is a Python QC-gate script, improved after its shortcomings surface with Codex, never a
hand edit — memory `feedback_script_qc_gates`): drafting workflow per chapter (Opus drafter →
adversarial critic → fix → re-critic → minors; ORIGINAL blocks byte-identical to the live chapter,
Lean route per item, deviations declared) → coordinator gate (ORIGINAL blocks by script, Lean
headers re-read for every declared deviation) → ONE COV fidelity packet to Codex (manifest of
packet shas as input-sha256; verdicts ACCEPT/CHANGES per unit, deviations ratified) → packaging
workflow (packager + validator per chapter; exact-bytes offers for `apply_errata_offer.py`,
sequenced offers validated in a sandbox after the previous offer + skeleton regeneration;
numbered pairs only over proof_only/accepted records under D-i, applied records take the
contextual proof-insertion shape of D132) → ONE exact-bytes approval packet per wave (manifest of
OFFER.json shas) → `ledger/bus/claude_tools/apply_wave.py <plan> --apply` (plan = decisions +
per-entry approval ids + mirror entries; `precheck_plan.py` and `--mirror-test` first; the tool
writes decision lines, applies with the PROMOTED applier, regenerates the census between
sequenced offers, operation-4 rebinds, ONE per-chapter EDITORIAL_NOTES mirror pass on the FINAL
chapter (anchors tokenised first, stale anchors resolved by paragraph body, same-text gaps
monotonic, multi-line macros), ONE status, latexmk) → render read (pdftotext) → DONE with hashes
and the full-paragraph mirror diff → Codex's C1 report offer mirrored byte-exact → ONE status.
Applier changes are staged rounds (fixer → adversarial critic on copies with live defaults
redirected → Codex bounded read → byte-copy promotion with PROMOTION.json + backup); a wave is
applied under the tool its approval packet names.
```

## Autonomy Pacing, the JSON helper

```text
- A JSON record with a generated rendering and a small helper (validated atomic writes with a
  generation, evidence required for terminal transitions, drift refusal pending reconciliation,
  advisory stop-certification) was trialled in an isolated prototype and promoted 2026-09-24
  (user approval that day): `ReferenceBook/ledger/bus/claude_tools/frontier.py` ("frontier/1
  prototype r2"), schema `FRONTIER_SCHEMA.md`, known limits in `PROMOTION_frontier.json` there.
```
