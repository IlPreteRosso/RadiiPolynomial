---
name: lean-build-guard
description: >-
  Guard against runaway Lean builds (a Lake package that silently clones dependencies and compiles Mathlib from source at 100 % CPU). Use before the first `lake build` / `lake env lean` in any package other than the main library, after editing a lakefile or manifest, when a second workspace shares the library's packages, or when the user reports Lean/Lake eating the CPU.
---

# lean-build-guard

Mathlib is NEVER compiled from source on this machine: every package consumes the prebuilt oleans in the main
library's `.lake/packages` (shared via `packagesDir`), a checkout's own copy of that store (the dev worktree since
2026-12-26, user) or the Mathlib cache. A `lean` process compiling a file under
`.lake/packages/mathlib/Mathlib/…` is a fault, not progress. History and evidence of the rules below:
`references/HISTORY.md`.

## Before the first build of any package that is not the main library
1. `scripts/lake_preflight.sh <package dir>` — in this order (read from the script 2026-12-12):
   (a) reads `packagesDir` from `lakefile.toml` (no other lakefile form): REFUSE if it does not contain `mathlib`;
   if `packagesDir` is absent it only WARNS (the package has its own dependency tree; run `lake exe cache get`
   first) and continues;
   (b) if a `lake-manifest.json` exists: REFUSE if its `packagesDir` or a path dependency's `dir` does not resolve
   from the package directory (the sign of a copied manifest);
   (c) RUNS `lake env true`, then REFUSES if that created a directory (to depth 3 in the package, or a new entry in
   `packagesDir`) or if its output mentions clone or download.
   Lake therefore runs BEFORE the clone check: a refusal at (c) reports a materialization that has already started,
   and what Lake created stays in place. The script checks no toolchain, manifest revision or built oleans. With no
   refusal its exit code is that of `lake env true`.
   Never copy a `lake-manifest.json` between packages: its relative paths resolve into a fresh location, where Lake
   clones all dependencies and compiles Mathlib.
   This preflight stays: run it once for every new or changed scratch package (user 2026-12-12).
2. The watchdog is optional and off by default (user 2026-12-12): no build has to arm it. To arm it for a build, for
   instance the first build of a new or changed package: `scripts/lean_watchdog.sh &` then `lake build …`. The
   watchdog kills the `lake`/`lean` processes the moment a Mathlib (or any `.lake/packages/*`) source file is being compiled, and prints
   what it killed. Its scope (read from the script 2026-12-12): every 2 s it reads the whole process table; it kills
   every `lean` process whose command line names a `.lean` file under any `.lake/packages/<package>/`, whichever
   session, worktree or package started it (another session's or Codex's build included, as far as this user may
   signal it), then runs `pkill -f '[/]bin/lake build'`, which stops every process of this user whose command line
   contains `/bin/lake build`, whichever tree it builds. A dependency
   tree outside a `.lake/packages/` path escapes it. It loops until it is stopped; it does not exit when the build
   ends. The runners `TWO_BASIS_RUN12/lean_tools/main_build.py`, `wt_run.py` and `trial_run.py` arm it only when
   called with `--watchdog` and terminate it afterwards (user 2026-12-12); a build started during their run is still
   within reach.
   Do NOT start the watchdog, by hand or through a runner's `--watchdog`, while another agent's or session's build may be
   running, unless that build is known to be covered by it on purpose: it would stop that build too. Stop a watchdog
   you started (by its pid) when your build ends.
   A correct setup rebuilds nothing of the dependencies (a link check finishes in seconds with
   "Built … (N jobs)" where N ≈ the number of library modules already present).
   After an authorized change of the LeanCert pin, missing imported LeanCert modules may need a source
   build in each checkout. Leave the watchdog off for that build, since it would also stop this legitimate
   work. Compiling Mathlib from source is still a fault.
3. Fresh checkout of the library itself: `lake exe cache get` BEFORE `lake build` (cache first, never a cold compile).

## Rules
- `lake update` is never run by an agent (dependency pins are the user's).
- Every build in a shared artifact tree runs under the agents-bus build key bound to that tree (kind `build`, e.g.
  `build-rp` for the library's `.lake`, `build-rb` for ReferenceBook's; one writer at a time).
- One writer per tree: every Lean command runs under the lock of its checkout (one lock per Lake root, named from
  the root's canonical path), through the RadiiPolynomial runners or an equivalent that takes the same lock files in
  the same order (`TWO_BASIS_RUN12/lean_tools/checkout_lock.py`). While the switch file `PARALLEL_CHECKOUTS_ON` of
  the lock directory `/Users/ilpreterosso/VSCode/Lean/RadiiPolynomial/tmp/lean_locks/` is absent, one Lean process
  runs on the machine. While it exists, one process per checkout may run in the two roots listed in the lock
  directory's `SHARED_ROOTS`. Eligible `direct` and `probe` runs start Lean from a captured
  environment. A light `check` starts Lake and can take the shared machine lock only when the runner
  verifies separate writable package stores for the two roots (D1). Keep to the authorized schedule.
  Where a Lake run must be alone, request the exclusive lock (`--heavy` for a runner check).
  A root build and any build with a target absent from `MEASURED_TARGETS` are exclusive (D8).
  With no targets listed, this includes all builds. Also exclusive are a heavy check (`--heavy`,
  when in doubt, `--heavy`), a run with `--watchdog`, and every run in another root. A third shared root needs its
  own trial (user 2026-12-12; protocol agreed with the second seat; trials T1b, T3, T3b). The runner refuses dependency-state mismatches (exit 3), including a missing requirement,
  a different Mathlib toolchain or a package HEAD off its manifest pin. Report refusals. A passed check does
  not guarantee every dependency artifact exists. A dedicated materialization or capture command (`lake
  exe cache get`, the preflight on the locked root, `lake env` to capture the environment) runs alone:
  `TWO_BASIS_RUN12/lean_tools/checkout_lock.py exclusive <Lake root> -- <command>`. The runners hold the locks until
  the command's whole process group has ended; if it has not ended within the drain time, the run ends with exit 4,
  the locks are released and the group stays recorded as unquiet in the lock directory, where later runs treat it
  as a leftover while it is alive. The agents-bus build key of the rule above still applies to both
  roots (no exemption; DECISIONS.md E8).
- Probe products (`probe --emit`): each `.olean` has a provenance record beside it, checked before every probe run
  that imports it. The record is a check against accident (a product older than its source, a failed or interrupted
  re-emit, a missing record, a product copied under another module name, a replaced `.olean`, a changed local dependency); it is not a signature: a
  writer of the output folder who edits both the `.olean` and the record is not stopped (DECISIONS.md N2). For a file
  with a `#lang lean4` line, `--deps` prints no import, so its output is no evidence of what the file imports; the
  runner's pre-check guards such a file (N4). Renamed earlier outputs (`.replaced_*`) and failed temporary outputs
  (`.partial_*`) accumulate in the output folders; no tool deletes them, and they are cleared only on the owner's yes
  to an exact list (K4). Real probes are spread over the two roots only when a probe chain is self-contained in its
  tree (each root emits its own producers); otherwise they stay serial and no benefit is claimed (J7).
- Prefer `lake env lean <file>` for single-file checks (reads oleans only) and `lake build <Module>` for targeted
  builds; a root `lake build` only by the coordinator.
- If CPU is pegged by Lean and no build was requested, the one-shot mode stays as a diagnostic (user 2026-12-12):
  `scripts/lean_watchdog.sh --once` lists (the first three matching command lines) and kills stray dependency
  compiles; it exits 1 after a kill, 0 when none is running. Caution: it stops dependency compiles and lake builds
  machine-wide, that is every matching `lean` process and every `/bin/lake build` process of this user, whichever
  checkout or session started them (the scope of step 2). It is not a blind stop: first list the matching processes without killing
  (`ps -Ao pid,command | command grep -E '[/]bin/lean .*\.lake/packages/|[/]bin/lake build'`) and identify whose
  build each one is; run `--once` only when none of them is another agent's or session's build, or when that build
  is known to be covered on purpose; otherwise stop only the process tree you own or are authorized to stop, by pid.
  Report what was killed and why it started (usually a bad `packagesDir`/manifest path).
