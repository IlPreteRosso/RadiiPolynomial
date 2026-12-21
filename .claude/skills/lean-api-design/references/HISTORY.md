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

## Escalation To Aristotle, stage 1, the probe record

```text
Probe 2026-09-19: a Mathlib-only tsum lemma round-tripped in ~10 min and compiled on
   v4.33.0 with standard axioms.
```

## Aristotle (deprecated 2026-12-12)

The user, 2026-12-12, verbatim: "Deprecate Aristotle entirely, its api is not longer free". The passages below left SKILL.md that day. Each is copied verbatim from SKILL.md as it stood before the change, in its original order. Nothing here is an instruction; no submission is made.

### Frontmatter description, the words removed (the only frontmatter change)

```text
the escalation ladder to Aristotle, 
```

### Opening paragraph, the clause removed

```text
which category of task; how a research-level gap is attacked; how Aristotle is used. Project API
```

### Worker Assignment, research-level gap row, as it stood

```text
- Research-level gap: the ladder of "Research-Level Gaps" (route note → skeleton →
  opus/Fable/Aristotle grind → golf → canonical install → book fill-in on the user's call).
```

### Peer Harnesses, opening paragraph, the sentence removed

```text
Aristotle is
neither; it is a dedicated prover, not a general model, and has its own course below.
```

### Peer Harnesses, adapter item 4, as it stood (the rule is kept in SKILL.md without the name)

```text
4. **What leaves the machine.** For a cloud model everything it reads is uploaded: the
   Aristotle data rule applies verbatim (library source yes; `docs/reference_book/`, the
   rewrite-edition `.tex`, `tmp/` and any text derived from the book no, unless the user
   has set the consent variable for that run). Launch from a shell that has not sourced
   `~/.zshrc`, so `ARISTOTLE_API_KEY` and other secrets are not in its environment; check
```

### Peer Harnesses, adapter item 6, as it stood (the gate and the golf pass are kept in SKILL.md without the name)

```text
   skill's Verification section and the Aristotle stage-2 gate: rebuild, per-declaration
   `#print axioms`, byte-identical statement, no upward imports, provenance under
   `tmp/<task>/checks/`. Then the stage-3 golf pass, since general models also produce
   search-shaped proofs.
```

### Antigravity entry, prose-math consults, the line as it stood

```text
   note, and hand that consolidated note (never the two raw scratches) to the Aristotle grind.
```

### Section "Escalation To Aristotle", whole, as it stood

```text
## Escalation To Aristotle

Aristotle (Harmonic's cloud prover, `aristotlelib` in `exterior/archive/legacy/data_pipeline`,
moved there 2026-10-22; run it as `source ~/.zshrc && cd exterior/archive/legacy/data_pipeline &&
uv run aristotle …`, memory `feedback_aristotle_env`) is a bounded
worker for a single extra-hard `sorry`, not a default step. Use it only after the local ladder
is exhausted: `exact?`/`aesop` (and `grobner` for polynomial equations: `polyrith` only throws
at the pinned Mathlib, whose `Mathlib/Tactic/Polyrith.lean` names `grobner` instead), then one sorry-closing pass (an Opus unit; a Fable
pass only after an Opus attempt stalled, under the Fable rule of Worker Assignment). Submit one
lemma with its dependency chain, never a whole file. Three stages, each gated on the last.

1. **Grind.** `source ~/.zshrc &&` before any command; the key is not loaded in tool shells,
   and never dump the environment afterwards. Submit through
   `generate_proofs.py aristotle --input <stmts.jsonl>` (async) or
   `aristotle submit "<prompt>" --project-dir <dir>`; record the project id in the ledger.
   Two things leave the machine: the whole `--project-dir` tree (tarred with no extension
   filter, minus that directory's own `.gitignore`) and the prompt string itself. Library
   source is fine in either. The reference-book PDFs under `docs/reference_book/` (untracked:
   `git ls-files docs/reference_book` lists nothing on 2026-12-12; the `.gitignore` entry also
   keeps the client's walker out),
   the rewrite-edition `.tex`, the `tmp/` experiment tree and any text derived from the book
   are not, in the tree or in the prompt. So never pass the checkout root as `--project-dir`:
   stage a scratch directory holding only `lakefile.toml`, `lean-toolchain`,
   `RadiiPolynomial/`, `RadiiPolynomial.lean` and the statement file, the layout
   `create_lean_project` in `generate_proofs.py` builds, and before submitting confirm that
   `find <dir> -type f ! -name '*.lean' ! -name lakefile.toml ! -name lean-toolchain`
   prints nothing. `book_to_proofs.py` puts book prose in the prompt by construction and is
   gated behind `ARISTOTLE_ALLOW_BOOK_TEXT=1`; do not invoke it from this skill.
   Aristotle resolves Mathlib on its side and runs its own toolchain (v4.28.0 as of
   2026-09-19, behind the library's pinned toolchain in `lean-toolchain`; the CLI warns on submit), so a returned proof
   is a candidate, not a result, until it compiles against the pinned toolchain in the nested
   checkout. Expect renamed Mathlib lemmas and `simp` set drift across that gap. Collect
   with `aristotle tasks <id>` (status) and `aristotle download <id> --destination <tar.gz>`.
   The archive is Aristotle's copy of everything uploaded, possibly edited, plus its own
   `lean-toolchain` and `lake-manifest.json`: take only the statement file out of it, diff
   it against the one submitted, and accept only the proof-body hunk. Keep `aristotlelib`
   current in the pipeline's `pyproject.toml`; a stale client 404s on the API.
2. **Trust surface.** Apply the project skill's Verification gate to the returned proof: rebuild,
   `#print axioms` for the target and for every declaration the diff touched (Aristotle may
   reach for `native_decide` or leave `sorryAx`), no upward imports, and a statement
   byte-identical to the one submitted. Keep the returned statement file under the task's
   `tmp/<task>/checks/` as provenance only, never the prompt or the uploaded tree. An
   escalated proof is a cloud result: it does not enter the EI training data or count toward
   the local prove rate unless its statement is first removed from the evaluation pool.
3. **Golf.** Aristotle proofs are search-shaped: long `have` chains, redundant rewrites,
   brute `nlinarith`/`simp` calls, and no use of the library's own API. Run the `lean-golfing`
   skill on the accepted proof on `opus` (golfing is judgment, user 2026-10-10) with the bounded
   goal: same statement, axiom set no larger, unfolding replaced by existing API lemmas, any
   generic sublemma the proof surfaces extracted into the right module. Re-run the trust gate
   after golfing, since golfing can pull in `decide` on large terms or `native_decide`.

The golfed proof is what gets committed. If Aristotle had to reprove something the library
should already offer, record it in the API insights ledger.
```

### Research-Level Gaps, step (3), as it stood

```text
opus units per sub-lemma, Fable on a reported obstacle (under the Fable rule of Worker
Assignment), Aristotle (the ladder above) on what
still resists — the sub-lemma's statement and its dependency chain only.
```
