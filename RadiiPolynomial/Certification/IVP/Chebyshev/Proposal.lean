import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.QLayer

/-!
# Finite matrix proposals for Chebyshev IVPs

Generate the comparison head from the polynomial and centre, or supply an independent
approximation. Pivoted rational elimination on the full component-by-mode block proposes
a return matrix. Use the resulting columns with `ChebCertQ.ChecksK` to validate both the
finite defect and leakage against the actual derivative.
-/

open MvPolyBridge RadiiPolynomial.Certification.Rational

namespace ChebyshevIVP

variable {L : ℕ}

/-- Exact finite comparison column with output component `l`, input component `j`,
and input mode `mn`. Its entries are output modes `0,…,N`. -/
def comparisonColumns (N : ℕ) (f : Fin L → CompPoly L) (centre : Fin L → Array ℚ)
    (l j : Fin L) (mn : ℕ) : Array ℚ :=
  if mn ≤ N then Array.ofFn fun n : Fin (N + 1) => dfFast f centre l j n mn else #[]

theorem comparisonColumns_getD (N : ℕ) (f : Fin L → CompPoly L) (centre : Fin L → Array ℚ)
    (l j : Fin L) (n mn : Fin (N + 1)) :
    (comparisonColumns N f centre l j mn).getD n 0 = compPolyDFQ f centre l j n mn := by
  rw [comparisonColumns, ite_eq_left (Nat.lt_succ_iff.mp mn.isLt), getD_ofFn_fin, dfFast_eq]

theorem comparisonColumns_getD_eq_jacColQ (N : ℕ) (f : Fin L → CompPoly L)
    (centre : Fin L → Array ℚ) (l j : Fin L) (n mn : Fin (N + 1)) :
    (comparisonColumns N f centre l j mn).getD n 0 =
      ((jacColQ N f centre j mn).getD l #[]).getD n 0 := by
  rw [comparisonColumns_getD]
  simp only [jacColQ, getD_ofFn_fin]

/-- Eliminate the left half of an augmented `[M | I]`. A missing pivot ends the proposal. -/
private def invertRows? (rows : Array (Array ℚ)) (dim : ℕ) : Option (Array (Array ℚ)) := do
  let mut work := rows
  for k in [0:dim] do
    let some pivot := (List.range' k (dim - k)).find? (fun i => (work[i]!)[k]! != 0)
      | none
    work := work.swapIfInBounds k pivot
    let pivotRow := work[k]!
    let pivotValue := pivotRow[k]!
    let unitRow := pivotRow.map (· / pivotValue)
    work := work.set! k unitRow
    for i in [0:dim] do
      if i != k then
        let row := work[i]!
        let factor := row[k]!
        if factor != 0 then
          work := work.set! i ((row.zip unitRow).map fun (a, b) => a - factor * b)
  return work

/-- Propose inverse columns for the full coupled finite head. Flatten both axes by
`(component, mode) ↦ mode + (N + 1) * component`. The result has input columns on the
outer array and output rows on the inner array. `encode` may round each output entry
before storage. Failure to find a pivot returns `none`. A returned array is proposal
data for the defect and leakage checks. -/
def proposeInverse (N : ℕ) (comparison : Fin L → Fin L → ℕ → Array ℚ)
    (encode : ℚ → ℚ := id) : Option (Array (Array ℚ)) := do
  let dim := L * (N + 1)
  let columns := Array.ofFn fun j : Fin dim =>
    let (m, mn) := finProdFinEquiv.symm j
    Array.ofFn fun l => comparison l m mn
  let rows := Array.ofFn fun i : Fin dim =>
    let (l, n) := finProdFinEquiv.symm i
    (Array.ofFn fun j : Fin dim => ((columns[j]!)[l]!).getD n 0) ++
    (Array.ofFn fun j : Fin dim => if i = j then 1 else 0)
  let reduced ← invertRows? rows dim
  return Array.ofFn fun j : Fin dim =>
    Array.ofFn fun i : Fin dim => encode (reduced[i]!)[dim + (j : ℕ)]!

/-- Read flat column-major arrays as the block columns of `IVP.HeadData`. Missing entries
are zero. Use this with proposed or imported data in the same layout. -/
def columnsOfArray (N : ℕ) (columns : Array (Array ℚ)) (l j : Fin L)
    (mn : ℕ) : Array ℚ :=
  if h : mn ≤ N then
    let col := finProdFinEquiv (j, ⟨mn, Nat.lt_succ_iff.mpr h⟩)
    Array.ofFn fun n : Fin (N + 1) =>
      (columns.getD col #[]).getD (finProdFinEquiv (l, n)) 0
  else #[]

theorem columnsOfArray_getD (N : ℕ) (columns : Array (Array ℚ)) (l j : Fin L)
    (n mn : Fin (N + 1)) :
    (columnsOfArray N columns l j mn).getD n 0 =
      (columns.getD ((mn : ℕ) + (N + 1) * (j : ℕ)) #[]).getD
        ((n : ℕ) + (N + 1) * (l : ℕ)) 0 := by
  rw [columnsOfArray, dite_eq_left (Nat.lt_succ_iff.mp mn.isLt), getD_ofFn_fin]
  rfl

end ChebyshevIVP
