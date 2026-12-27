---
name: library-drill
description: Stress-test a Lean library on concrete claims from rigorous-numerics papers and identify which proof steps its abstractions guide or make reusable.
---

# Library drill

A drill tests a specified claim from a published problem in scratch against the existing library.
Identify any change to the original problem and distinguish a literal claim from an adapted claim or an auxiliary lemma.
Record which mathematical step the library supplied and the first missing implication, if any. Keep library files unchanged.

In "The proof", step 1 says what the claim and its files must be; steps 2 to 4 are the prover's work. "Stages" says who fixes the claim, who attacks the proof and who writes the record; what each stage reads and must produce is in [references/PROTOCOL.md](references/PROTOCOL.md).

## The proof

1. Pick a consequential claim in a specific example. Give the reader a Comparator `Challenge.lean` identifying the paper, theorem/table, actual data, norm and exact target. Place `Solution.lean` beside it to show which endpoint proves that target. Keep the statement independent of the solution and link both from the example. In a drill both files are scratch; a shipped example keeps them in `verification/comparator/<example path>/`. For a batch, vary equation, basis, operator, domain and norm. Reuse a known construction when the new case tests a distinct obligation, transfer question or failure condition. State that question in the selection record.
2. Work backward from the conclusion. Name the coefficient algebra, state and norm, the map or scalar being observed, and the identity and bound that connect it to the computation. Keep the paper’s data, conventions and target fixed. Choose a different proof path when it discharges those obligations more directly.
3. Carry the example’s numerical input into Lean. Keep `Numbers.lean` for the data, `Certificate.lean` for the verified bounds, and `Face.lean` for the existence theorem; connect any physical corollary to that theorem. Prove or verify each finite, tail and analytic estimate the theorem consumes. An assumed paper enclosure or a replay of its final scalar inequalities is a partial drill. Name the first unproved link. Verify the exact types and axioms, replay independently, and distinguish actual Comparator verification from a compile-only readback.
4. Report what the caller supplied, what an existing declaration supplied, and what had to be built in scratch. Test a proposed reusable interface on a second distinct construction when available. Finish with a concrete verdict about how the abstraction influenced the proof choice and where it stopped helping.

Stop when the drill has become a fight with computations: record what it taught and leave the rest (user 2026-12-01: "if some example ended up being wrestling with computations then we can learn what we need from it and feed it to the abstraction layer and forget about the rest of mechanical number crunching").

## Stages

The prover, the critic and the checkers are fresh workers: no one checks their own work. The independent critic is valuable for research claims; keep its use proportionate to the decision, without turning every edit into a campaign.

1. **Choose.** Candidate claims with the ground for each: which open question of the record the claim decides. An adversarial reviewer opens the source, corrects the statement and keeps, reserves or rejects it.
2. **Plan.** The drill block: source with its edition, claim, data, norm, and the cut to prove first if the claim is long. No proof route and no feasibility figure, and the ground stays out of it.
3. **Freeze.** The `Challenge.lean`, statement only. An independent checker writes the claim from the source before opening the Lean file, compares the two, and tests whether a trivial or degenerate object satisfies the statement. Then the file is frozen by hash.
4. **Prove.** A fresh prover with the frozen file, the source, the library and Mathlib alone, a search log and a budget.
5. **Attack.** A critic compiles the solution again, looks for assumed bounds, and searches the library by statement shape for what the prover built by hand.
6. **Close.** A finalizer applies the true fixes and writes the record. The first use stands: an overlooked library declaration is recorded, and the proof is not rewritten with it.
7. **Tabulate.** One table for the drill, copied from the records. Then one row in the matrix of all drills by a writer, and an adversarial checker who returns a list of fixes.

## Read the outcome

Distinguish three outcomes that all look like "the library did not do it":

- **Non-completion.** The budget ended with a goal open. State the exact goal. It is no evidence that something is missing.
- **A missing public operation.** Name the step supplied by hand and the scope of the search by statement shape. If the critic finds a usable declaration, record an issue of discovery or placement instead.
- **An independently established obstruction.** A proof or a compiled counterexample, separate from the failed attempt, shows that the route cannot work.

A direct proof can be the right outcome: a drill that uses no library declaration is a valid record, and its row says so.

## Record

Three cells carry the result:

- **Which statement paid.** Full names of the library declarations that carried a step. That a name is reached by the proof term does not show that it carried the step.
- **The first missing implication.** The goal, the declarations tried with the hypothesis that did not match, and the weakest statement found that closes it, stated for the family.
- **The kind of gap.** None, a missing statement beside existing ones, or a missing layer.

Count the lines written by hand for the bounds apart from those for the other parts of the proof (admission of the data, frame, selection, detection, return, uniqueness). The other parts come first in the structural work (user 2026-12-26: "let's make the parts apart from *producing the bounds* elegant and powerful before pursuing producing bounds").

Report a hint count only where a comparison is claimed. A count from one proof alone measures no saving.

State what is missing to others only after the matrix row has been checked: twice such a wording had to be corrected in every place it had reached.

## From a drill to the library

A missing layer is what the drills look for. Record a single missing lemma at its first report and keep a tally; a lemma that is only a convenience becomes a library candidate when it is reported again (user 2026-12-18: "we are looking for a missing layer; if this one lemma repeated got reported then sure we can add it"). Repetition is not the only ground: the library takes only what is compiled and what "removes recurring proof work, makes a proof possible, or decides how a proof is chosen" (user 2026-12-26). Before claiming transfer, test a second use. A general statement may change a mathematical choice without shortening either proof. A drill releases nothing; the library work is a separate unit under the project's own gate.
