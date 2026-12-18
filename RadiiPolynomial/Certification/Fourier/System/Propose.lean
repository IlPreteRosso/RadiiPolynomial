import RadiiPolynomial.Certification.Fourier.System.Checks

/-!
# Authoring tools of the rational record (untrusted)

The functions of this file are evaluated by `#eval` while a record `Q : SystemFourierLeafQ L T`
is being built. They are outside the trusted path: no soundness file and not `Certify.lean`
imports this module, no theorem reads them, and the two predicates of `Checks.lean` verify
whatever data the record finally holds. Each returns a proposal for one group of fields, in the
order of work of `Data.lean`:

* step (3): `headBlockQ Q.tables` returns the head block of `μmix − J` at the centre (rows `(i, n)`,
  columns `(j, k)` over `finRange L × headList`, component-major); a caller inverts it
  numerically outside Lean and passes the rounded inverse to `headTableOfArray` as `Mh`.
  `tightX` returns the smallest accepted absorption bounds `x` (the left side of the checked
  clause `∑ l, ∑ m, |Pinv i m| errQ m l ≤ x i`); `θ` is then chosen in `[max_i x i, 1)`, and `N₁`
  is raised if no such `θ` exists.
* step (4), with placeholder budgets (the masses do not read the budgets): `tightBZ₀ Q.tables`,
  `tightBZ₁ Q.tables`, `tightBΛ`, `tightβ` and `tightY₀ Q.tables` return the smallest
  nonnegative budgets the mass clauses of `ChunkChecks` accept (the maxima of the record's own
  mass functions over the lists, and `0`), rows `i`, columns `j`; `Z₀ Z₁ Λ` are then taken at
  least their row sums. `tightBΛ`, `tightβ` and `tightX` read no table.

`tightBZ₀`, `tightBZ₁` and `tightBΛ` return `List (List ℚ)` (rows `i`, columns `j`), `tightβ`
and `tightX` return `List ℚ`, and `tightY₀` one rational; a caller transcribes the lists into the
record's matrix and vector fields (`!![…]`, `![…]`), rounded upward.
-/

open MvPolyBridge

namespace RadiiPolynomial.Certification.Fourier.System

namespace SystemFourierLeafQ

variable {L T : ℕ} (Q : SystemFourierLeafQ L T) (t : Tables)

/-- The tight `bZ₀` (untrusted, for `#eval`): `max_{k ∈ F} z0Mass t i j k`, rows `i`. -/
def tightBZ₀ : List (List ℚ) :=
  (List.finRange L).map fun i => (List.finRange L).map fun j =>
    qmax (Q.headList.map (Q.z0Mass t i j))

/-- The tight `bZ₁` (untrusted, for `#eval`): the maximum of the near cost
`qmax (Q.nearCols.map (Q.nearMass t i j))` and the far cost `Q.farMass t i j`, rows `i`; a caller
evaluates the two terms separately to see which is active. -/
def tightBZ₁ : List (List ℚ) :=
  (List.finRange L).map fun i => (List.finRange L).map fun j =>
    max (qmax (Q.nearCols.map (Q.nearMass t i j))) (Q.farMass t i j)

/-- The tight `bΛ` (untrusted, for `#eval`): head masses, window entries and far caps, rows `i`. -/
def tightBΛ : List (List ℚ) :=
  (List.finRange L).map fun i => (List.finRange L).map fun j =>
    max (max (qmax (Q.headList.map (Q.axHeadMass i j)))
      (qmax (Q.offWindow.map fun k => cabsU (Q.Dinv k i j)))) (Q.axFarEntry i j)

/-- The tight `β` (untrusted, for `#eval`): the centre norm bounds. -/
def tightβ : List ℚ := (List.finRange L).map Q.centreNorm

/-- The tight `Y₀` (untrusted, for `#eval`): the largest defect row bound. -/
def tightY₀ : ℚ := qmax ((List.finRange L).map (Q.y0Row t))

/-- The head block of `μmix − J` at the centre (untrusted, for `#eval`; pass `t = Q.tables`):
rows `(i, n)` and columns `(j, k)` over `finRange L × headList` in component-major order, the
layout of `headTableOfArray`, with the entry `[n = k] muMixQ n i j − kerAt t i j (n − k)` (the
kernel is exact in the table once `w` covers its atoms). A caller inverts it numerically outside
Lean and passes the rounded inverse to `headTableOfArray` as `Mh`. -/
def headBlockQ : List (List (ℚ × ℚ)) :=
  let modes := (List.finRange L).flatMap fun i => Q.headList.map fun n => (i, n)
  modes.map fun r => modes.map fun c =>
    csub (if r.2 = c.2 then Q.muMixQ r.2 r.1 c.1 else (0, 0)) (Q.kerAt t r.1 c.1 (r.2 - c.2))

/-- The tight `x` (untrusted, for `#eval`): the absorption sums `∑ l, ∑ m, |Pinv i m| errQ m l`,
rows `i`; a larger `N₁` makes them smaller, and `θ` must lie in `[max_i x i, 1)`. -/
def tightX : List ℚ := (List.finRange L).map fun i => ∑ l, ∑ m, |Q.Pinv i m| * Q.errQ m l

end SystemFourierLeafQ

end RadiiPolynomial.Certification.Fourier.System
