History moved out of SKILL.md and references/pipeline_commands.md, references/contract_digest.md of the skill unformalization on 2026-12-12. The skill holds the rules in force; nothing here is an instruction.

Each passage below is copied verbatim, in its original order, under the place where it stood (text as of the first review pass of 2026-12-12); the last section holds baseline passages that the first pass replaced or cut.

## From SKILL.md

### §2, Stage 0, step 5 (before the move)
5. Contract + style frozen for the wave; a PILOT unit first (E1 Core was the pilot; its checker's
   rulings became §7.1–7.11 before wave 1). Codex reviewed the contract before wave 1 (seven positions).

### §2, Stage 5 (before the move)
Stage 5 — NARROW RECHECK (Opus) when the round had an ERROR or MAJOR (also run in most other units:
16 of 26 had a recheck). One-word leftovers may be applied by the coordinator.

### §2, defect profile (before the move)
Defect profile to expect (PROGRESS + FINDINGS): one ERROR in 26 units (E4 AutoPolyFDeriv, a Convention
wording); MAJORs came from (a) a property smuggled into a Definition (§7.5: C2 S1, C5 T3, D3 P-1),
(b) a route sentence a probe refuted (C5 T1 `simp` at k=0; C4 O1 unused private helper), (c) an
external definition described beyond its domain (D1 `ofIntervalRat`, p>0; §7.58). Hence P1–P4.

### §3, opening sentence (before the move)
Written from the 2026-10-11 re-pin (library 5d0fa4f → d6fda60; 61/129 companions changed; records in
`_records/repin_20261011/`), amended after the 2026-10-21 re-pin, and followed at every re-pin since

### §3, R1, registry diff (before the move)
    (`diff $UNF/_sidecar_prev/ALL_FQNS.txt $UNF/_sidecar/ALL_FQNS.txt`; 2026-10-11: −1 FQN, the removed private
    `ChebyshevIVP.summable_norm_shift`).

### §3, R3 (before the move)
R3. Snapshot every companion before editing: `_records/repin_<date>/before/<Dir>/<File>.tex`
    (129 files on 2026-10-11; copy command not recorded). Checkers diff against it.

### §3, R5–R7 (before the move)
R5. Re-pin drafters: one Opus per group (2026-10-11: 7 groups = the docstring-sweep grouping, together
    the 114 companions that mention a docstring; names in `references/records_layout.md`). Each returns
    `REPIN_<Group>.md` (COMPANIONS / EDITS / LINE REFS / GATES / OBSTACLES).
R6. Re-pin checkers: one Opus per group, read-only, `CHECK_REPIN.md` (checks C1 scope … C7 removed
    environments; diff -u against `before/`) → `CHECK_<Group>.md`. 2026-10-11: 0 MAJOR, 7 MINOR, all
    applied by the coordinator.
R7. Gates over everything: `(cd $UNF && python3 _tools/gates.py)` → `129/129 pass`.

### §3, consequences of the tool code, first bullet (before the move)
  found exactly once"). Exercised 2026-10-21: re-drafted and new companions carried the old pin `6fe51ba` until the
  finalization at `5b2bfd4` (0 fails).

### §3, "Deleted and new API files" (before the move)
  `LAUNCH_UNITS.md`. The launch units then cover `API_FILES.txt` exactly (2026-10-21: 27 units, 115 files).
AS EXECUTED, R1 ran before that edit as `signatures.py --file <the API_FILES entries>`: the default form reads the stale
`launch_units.json` and fails with `LEAN FAILED`. After the removal and the edit the planner reports `orphans: none`
(`_records/finalize_5b2bfd4_plan/PLANNER.txt`; phase 0 reported 37 companion and 37 launch-unit-entry orphans).

### §4, unit sizing, cohorts, model tiers (before the move)
  file is its own unit → 36 units for 129 files on 2026-10-10; 39 units for 140 files at 3dc787e (2026-11-10).
- Launch units (hand-merged): 26 units on 2026-10-10, A1–A4 (Algebra), B1–B9 (Analysis; B1 = five singleton files),
  C1–C6 (Applications), D1–D3 (Certification), E1–E4 (Core, Operators, Tactic); 38 units covering 140 files in
  `_tools/launch_units.json` on 2026-12-12 (A4, B6, E4 dropped; B9b, B9c, B10–B12, C7, C8, D4, D5, E5, E6, W1–W4 added).
  Checker cost tracks sidecar rows, not files (B9 WeightedL1 on 2026-10-10: 8 files, 3,074 lines, 341 rows).
- Waves: a pilot unit (E1) → contract v1.2 → waves of ≤ 5 drafters (2026-10-10) with the contract, style and
  tools FROZEN per wave (§6 last bullet); checkers launch as drafters finish. Re-pin: 7 group units.
- Tiers: Fable = coordinator (main session); Opus at effort high = drafters, checkers, fixers, library edits;
  Haiku 5.5 medium = freeze / repin_finalize / mechanical recipes; Codex = sampled audits + contract
  review. A Fable subagent only when necessary and while the Fable window is not ahead (§2; `~/.claude/CLAUDE.md`,
  amendment of 2026-11-15).
- Scale reference: the full campaign ran from the afternoon of 2026-10-10 to 2026-10-11 (one rate-limit halt);
  the re-pin, library sweep included, ran within 2026-10-11.

### §6, process lessons, harness classifier (before the move)
- The harness classifier refused edits of UBIQUITOUS_LANGUAGE.md twice → write the replacement to a
  file for the user (`_records/docstring_sweep/GLOSSARY_FIXES.md`); it also flags some multi-command
  Bash lines as destructive — split them. The Edit tool needs a prior Read.

## From references/pipeline_commands.md

### §0, inventory output (before the move)
`<n> files; <m> units` (2026-10-10: 129 files; 36 units; 2026-11-10 at 3dc787e: 140 files, 39 units).

### §1, publication output (before the move)
  `ALL_FQNS: n` (2026-10-11: 3311 lines); exit 0.

### §9, last bullet (before the move)
- 2026-10-11 (legacy form, as executed): `{5d0fa4f}` → `{d6fda60}` in 129/129, build 129/129 OK, gates 129/129, 26
  freezes (PROGRESS.md).

### §10, docstring_remarks.py output (before the move)
prints `<n> files, <p> paragraphs` + a per-top-directory table (2026-10-11: 114 files, 511 paragraphs).

### §10, full library build (before the move)
(HANDOFF §4 form; library side only; 2026-10-11: 4414 jobs PASS). Never `lake --dir`.

### §12, test of the helper (before the move)
`signatures.py` (else sidecar changes are invisible). Tested 2026-10-11 at d6fda60: no CHANGED lines,
`checked 129 frozen files; 129 API files`. Kept as

### §12a, record of the F1 regression (before the move)
Exit 0 complete, 1 incomplete, 2 refused (bad prefix without trailing `.`, unknown unit). Record of the F1 regression:
the deferF F1 scope compares to 306 = REMOVED 72 / ADDED 58 / SIGCHG 176 (the display-name probe showed 304).

## From references/contract_digest.md

### Opening paragraph, version history (before the move)
The contract file is authoritative; this digest says what each section governs and quotes the
operative clause of every ruling. Version history (line 3): v0 (kept at `_records/CONTRACT_v0_fc5bb6e5.md`)
→ v1 = v0 + Codex's seven positions → v1.1 = pilot drafter's mechanics (§6) → v1.2 = pilot checker's
eleven rulings (§7) → v1.2a = trust-boundary wording (Codex C1), freeze inventory incl. per-unit
registry copies (Codex C2), §7.12–15 + tool fixes. §7.16–7.70 and §8 were appended during the waves
and the close-out (2026-10-10/11). Each unit's MANIFEST

## From the baseline SKILL.md (passages the first review pass of 2026-12-12 replaced or cut; copied here so nothing is lost)

### §2, Roles (baseline; superseded by the tier rule of ~/.claude/CLAUDE.md, amendment of 2026-11-15, and the cohort relaxation of 2026-11-26)
Roles (CONTRACT §5 + HANDOFF §4 + memory `feedback_subagent_model.md`): **Fable coordinates only**
(rulings, briefs, hand-checks, small residual edits); **Opus 5.5** = drafters, checkers, fixers,
re-pin drafters/checkers (judgment units; checkers at effort high per the subagent-model note);
**Haiku 5.5, effort medium** = recipe-plus-script steps (`freeze.py`, `repin_finalize.py`), with
the coordinator hand-checking the first MANIFEST; **Codex** (peer on the agents bus) = audit of the
sampled units. Pin the model on every Agent call; ≤ 5 agents in flight; never terminate a fired agent.

### §3, opening (baseline)
As executed once, 2026-10-11 (library 5d0fa4f → d6fda60; 61/129 companions changed; records in
`_records/repin_20261011/`). The trigger was the user's word ("do the repin"); companions are correct
AT THEIR PIN, so a re-pin is a separate campaign, never automatic (§8 last bullet).

### §3, R5 (baseline)
R5. Re-pin drafters: one Opus per group (2026-10-11: 7 groups = the docstring-sweep grouping:
    Algebra 16, Analysis1 20, Analysis2 24, Certification 11, Applications1 16, Applications2 12,
    Core+Operators+Tactic 15 = the 114 companions that mention a docstring). Each returns
    `REPIN_<Group>.md` (COMPANIONS / EDITS / LINE REFS / GATES / OBSTACLES).

### §4 (baseline, whole section)
## 4. Unit sizing, cohorts, model tiers

- Inventory rule (`inventory.py`): one directory family per unit, ≤ 8 files and ≤ 3600 lines; a big
  file is its own unit → 36 units (U01–U36) for 129 files / 37,877 lines / 2,968 regex declarations.
- Launch units (hand-merged): 26 units A1–A4 (Algebra), B1–B9 (Analysis; B1 = five singleton files),
  C1–C6 (Applications), D1–D3 (Certification), E1–E4 (Core, Operators, Tactic). Sizes: 2–8 files,
  263–3,286 source lines, 15–341 sidecar declarations (B9 WeightedL1: 8 files, 3,074 lines, 341 rows;
  D2: 2 files, 2,216 lines, 215 rows). Checker cost tracks sidecar rows, not files.
- Waves: a pilot unit (E1) → contract v1.2 → waves of ≤ 5 drafters with the contract, style and
  tools FROZEN per wave (§6 last bullet); checkers launch as drafters finish. Re-pin: 7 group units.
- Tiers (HANDOFF §4): Fable = coordinator only; Opus = drafters, checkers, fixers, library edits;
  Haiku 5.5 medium = freeze / repin_finalize / mechanical recipes; Codex = sampled audits + contract
  review. Fable subagents only on the user's explicit word.
- Scale reference: the full campaign ran from the afternoon of 2026-10-10 to 2026-10-11 (one rate-limit halt);
  the re-pin, library sweep included, ran within 2026-10-11.


### §6, process lessons, first bullet (baseline)
- NEVER change contract, style or tools under a running drafter; changes are announced in the next
  wave's briefs (§6). One drafter read a stale contract copy after §7.51–55 were appended mid-wave.
  New rulings DO apply to units still open at check/fix time (C5 FINDINGS, contract point 1).

### §2, Stage 0, step 2 (baseline)
2. Launch units: merge small UNITS into launch units by hand → `LAUNCH_UNITS.md` +
   `_tools/launch_units.json` (`[{"unit","from","files"}]`). No tool writes this file. The first merge
   was done by the coordinator and is not recorded beyond "merged from UNITS.md" (UNSETTLED); the re-pin
   edit after deleted or new files is recorded in §3, "Deleted and new API files".
