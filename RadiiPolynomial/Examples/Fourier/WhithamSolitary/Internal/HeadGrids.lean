import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicHead

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary

inductive WaveCase | gravityCase | capillaryCase deriving DecidableEq
def WaveCase.data : WaveCase → WaveData | .gravityCase => gravity | .capillaryCase => capillary
def WaveCase.matrixNums : WaveCase → Array Int
  | .gravityCase => WhithamCompact.gravityNums
  | .capillaryCase => WhithamCompact.capillaryNums

def caseMatrix : (w : WaveCase) → Matrix (Fin (w.data.order+1)) (Fin (w.data.order+1)) ℚ
  | .gravityCase => gravityMatrix
  | .capillaryCase => capillaryMatrix
def WaveCase.ud : WaveCase → ℕ
  | .gravityCase => 70644832036585439579703242932819190150912315369787022209668130086584320
  | .capillaryCase => 1311428427553407432527943159328097997412152528378524028254963672025466227025510400
def WaveCase.bd (_ : WaveCase) : ℕ := WhithamCompact.gridDen

def integerAt (x : ℚ) (d : ℕ) : ℤ := (x * (d : ℚ)).num

private def projValue (n : ℕ) : ℚ := WaveData.diagonal n * WaveData.rowValue n
private def projSecond (n : ℕ) : ℚ := WaveData.diagonal n * WaveData.rowSecond n

/-- Solve the two-by-two Gram system once, before enumerating coefficients. -/
private def projectionScalars (p : WaveData) : ℚ × ℚ :=
  let g00 := p.moment WaveData.rowValue (fun n => projValue n.val)
  let g02 := p.moment WaveData.rowValue (fun n => projSecond n.val)
  let g22 := p.moment WaveData.rowSecond (fun n => projSecond n.val)
  let t0 := p.moment WaveData.rowValue p.rawCoeff
  let t2 := p.moment WaveData.rowSecond p.rawCoeff
  let det := g00 * g22 - g02 ^ 2
  ((g22 * t0 - g02 * t2) / det, (g00 * t2 - g02 * t0) / det)

private def projectedTable (p : WaveData) : Array ℚ :=
  let corrections := projectionScalars p
  Array.ofFn fun n : Fin (p.order + 1) =>
    p.rawCoeff n - projValue n.val * corrections.1 - projSecond n.val * corrections.2

private theorem projectedTable_get (p : WaveData) (i : Fin (p.order + 1)) :
    (projectedTable p)[i.val]! = p.projected i := by
  simp [projectedTable, projectionScalars, projValue, projSecond, WaveData.projected, WaveData.gramDet, i.isLt]

def centerNums (w : WaveCase) : Array ℤ :=
  (projectedTable w.data).map fun q => integerAt q w.ud

private theorem centerNums_get (w : WaveCase) (i : Fin (w.data.order + 1)) :
    (centerNums w)[i.val]! = integerAt ((projectedTable w.data)[i.val]!) w.ud := by
  simp [centerNums, projectedTable, i.isLt]

def ExactCenter (w : WaveCase) : Prop := ∀ i : Fin (w.data.order + 1),
  ((centerNums w)[i.val]! : ℚ) / (w.ud : ℚ) = w.data.projected i

private def centerGridOK (w : WaveCase) : Bool :=
  let table := projectedTable w.data
  let d := w.ud
  (List.finRange (w.data.order + 1)).all fun i =>
    let q := table[i.val]!
    decide ((integerAt q d : ℚ) / (d : ℚ) = q)

private theorem centerGrid_sound (w : WaveCase) (h : centerGridOK w = true) :
    ExactCenter w := by
  intro i
  have hi : i ∈ List.finRange (w.data.order + 1) := by simp
  have hpoint := of_decide_eq_true (List.all_eq_true.mp h i hi)
  rw [centerNums_get, ← projectedTable_get]
  exact hpoint

theorem center_exact (w : WaveCase) : ExactCenter w :=
  centerGrid_sound w (by cases w <;> native_decide)

theorem matrix_exact (w : WaveCase) (i j : Fin (w.data.order + 1)) :
    (w.matrixNums[i.val + (w.data.order + 1) * j.val]! : ℚ) / (w.bd : ℚ) =
      caseMatrix w i j := by
  cases w <;> rfl

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
