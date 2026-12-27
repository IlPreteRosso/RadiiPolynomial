History moved out of skills/lean-build-guard/SKILL.md on 2026-12-12. The SKILL.md holds the rules in force; nothing here is an instruction.

# Part 1. Passages moved out on 2026-12-12 (verbatim)

## Before the first build, step 1 (the incident behind the manifest rule)

Never copy a `lake-manifest.json` between packages (2026-09-14 incident: a copied
   manifest's relative paths resolved into a fresh location, Lake cloned all dependencies there and began compiling
   Mathlib: 100 % CPU, 4 GB, killed by hand).

# Part 2. Superseded text of the copy of 2026-09-20, replaced in the review of 2026-12-12 (verbatim)

## Step 1 (description of the preflight; replaced by a description read from the script)

1. `scripts/lake_preflight.sh <package dir>` — verifies `lakefile.toml`'s `packagesDir` resolves to an EXISTING
   directory that already contains `mathlib`, that any `lake-manifest.json` was generated in place (its `packagesDir`
   and path-dependency `dir` entries resolve), runs `lake env true` and refuses if that created any new directory
   (= Lake started cloning).

## Rules (bus lock name; no such key on the bus)

- Every build in a shared artifact tree runs under the agents-bus `lake-build` lock (one writer at a time).

## Rules (--once; scope added 2026-12-12)

- If CPU is pegged by Lean and no build was requested: `scripts/lean_watchdog.sh --once` lists and kills stray
  dependency compiles; report what was killed and why it started (usually a bad `packagesDir`/manifest path).

# Part 3. Superseded text, replaced on 2026-12-27 (verbatim)

## Rules (the reason why Lake commands run alone; the dev worktree got its own packages store on 2026-12-26)

  (`check`, `build`; the two roots share one packages store)
