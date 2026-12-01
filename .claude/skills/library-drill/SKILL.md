---
name: library-drill
description: Stress-test a Lean library on concrete claims from rigorous-numerics papers and identify which proof steps its abstractions guide or make reusable.
---

# Library drill

1. Pick a consequential claim in a specific example. Give the reader a Comparator `Challenge.lean` identifying the paper, theorem/table, actual data, norm and exact target. Place `Solution.lean` beside it to show which endpoint proves that target. Keep the statement independent of the solution and link both from the example. For a batch, choose different mathematical demands.
2. Work backward from the conclusion. Name the coefficient algebra, state and norm, the map or scalar being observed, and the identity and bound that connect it to the computation. Keep the paper’s data, conventions and target fixed. Choose a different proof path when it discharges those obligations more directly.
3. Carry the example’s numerical input into Lean. Keep `Numbers.lean` for the data, `Certificate.lean` for the verified bounds, and `Face.lean` for the existence theorem; connect any physical corollary to that theorem. Prove or verify each finite, tail and analytic estimate the theorem consumes. An assumed paper enclosure or a replay of its final scalar inequalities is a partial drill. Name the first unproved link. Verify the exact types and axioms, replay independently, and distinguish actual Comparator verification from a compile-only readback.
4. Report what the caller supplied, what an existing declaration supplied, and what had to be built in scratch. Test a proposed reusable interface on a second distinct construction when available. Finish with a concrete verdict about how the abstraction influenced the proof choice and where it stopped helping.
