import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQEntryBound
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQSymbols
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQBudgets
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowCheck

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

/-- A proposed outward entry magnitude in units of 1/symbolGrid.
Correctness is separately checked by pqEntryOK. -/
def pqEntryCap (d : RowInputs) (hs : Array GridBox) (r : RowProducts) (s : ℕ) : ℤ :=
  let j := d.order+1+s
  let p0 := r.c0[d.order+j]?.getD 0
  let p2 := r.c2[d.order+j]?.getD 0
  let h := hs[s]!
  let numer := 2*max |symbolGrid*p0+d.alphaBox.lo*p2| |symbolGrid*p0+d.alphaBox.hi*p2|
  let denom := ((d.bDen*d.uDen:ℕ):ℤ)*min |h.lo| |h.hi|
  (symbolGrid*numer+denom-1)/denom

def pqCaps (d : RowInputs) (hs : Array GridBox) (r : RowProducts) : Array ℤ :=
  Array.ofFn fun s : Fin d.order => pqEntryCap d hs r s.val

def pqCapCheck (d : RowInputs) (hs : Array GridBox) (r : RowProducts) (caps : Array ℤ)
    (s : ℕ) : Bool :=
  let j := d.order+1+s
  let h := hs[s]!
  pqEntryOK (r.c0[d.order+j]?.getD 0) (r.c2[d.order+j]?.getD 0)
    ((d.bDen*d.uDen:ℕ):ℤ) caps[s]! d.alphaBox.lo d.alphaBox.hi h.lo h.hi

def pqCapMass (n : ℕ) (caps : Array ℤ) : ℤ :=
  ((List.range n).map fun s => caps[s]!^2).sum

def pqRowCheck (d : RowInputs) (hs : Array GridBox) (budgets : Array ℕ) (i : ℕ) : Bool :=
  let r := products d i
  let caps := pqCaps d hs r
  (List.range d.order).all (pqCapCheck d hs r caps) &&
    decide (pqCapMass d.order caps * pqMassScale ≤ (budgets[i]!:ℤ)*symbolGrid^2)

def pqRowsCheck (w : WaveCase) (start count : ℕ) : Bool :=
  let d := prepared w
  let hs := symbolTail w
  let budgets := pqRowBudgets w
  (List.range' start count).all (pqRowCheck d hs budgets)

theorem pqRowCheck_from_block (w : WaveCase) (start count i : ℕ)
    (h : pqRowsCheck w start count = true) (hlo : start ≤ i) (hhi : i < start+count) :
    pqRowCheck (prepared w) (symbolTail w) (pqRowBudgets w) i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo,hhi⟩)

theorem pq_checked_parts (d : RowInputs) (hs : Array GridBox) (budgets : Array ℕ) (i : ℕ)
    (h : pqRowCheck d hs budgets i = true) :
    let r := products d i
    let caps := pqCaps d hs r
    (List.range d.order).all (pqCapCheck d hs r caps) = true ∧
      pqCapMass d.order caps * pqMassScale ≤ (budgets[i]!:ℤ)*symbolGrid^2 := by
  simp only [pqRowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
