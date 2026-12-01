import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedDerivative

/-! The eight columns whose inverse head needs the signed cancellations
of the original operator defect. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial.PackedPolynomial
open scoped Polynomial

def actualJ (e : Fin 8) : ℕ := exceptions[e.val]!
private def slot (n m : ℕ) := n + 149*m
private def Ddef : ℤ := derivativeDenom*scale

def rawDerivAt (k j : ℕ) (n m : ℤ) : ℤ :=
  (derivativeCoeff ((k:ℤ)-j) n m + (if j=0 then 0 else derivativeCoeff ((k:ℤ)+j) n m)) -
    (if k=j ∧ n=0 ∧ m=0 then 32*scale*piSquareNum*(j:ℤ)^2 else 0)

private def aTable (i k : ℕ) : Array ℤ :=
  Array.ofFn fun n : Fin (slot 48 48+1) =>
    inverseInt i k (((n.val%149:ℕ):ℤ)-24) (((n.val/149:ℕ):ℤ)-24)

private def dTable (k j : ℕ) : Array ℤ :=
  Array.ofFn fun n : Fin (slot 100 100+1) =>
    rawDerivAt k j (((n.val%149:ℕ):ℤ)-50) (((n.val/149:ℕ):ℤ)-50)

private def defectFormula (i j : ℕ) : Expr :=
  (List.range 21).foldl (fun e k => e.add (scalar (-1)
    ((tableExpr (aTable i k)).mul (tableExpr (dTable k j)))))
    (Expr.shift (slot 74 74) (.const (if i=j then Ddef else 0)))

set_option maxHeartbeats 0 in
private def rowData0 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 0)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData1 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 1)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData2 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 2)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData3 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 3)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData4 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 4)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData5 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 5)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData6 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 6)) 320 149 21 : String)

set_option maxHeartbeats 0 in
private def rowData7 : String :=
  eval% (WitnessData.planes (fun i => defectFormula i (actualJ 7)) 320 149 21 : String)

private def allRows : Array (Array Int) :=
  #[WitnessData.read rowData0, WitnessData.read rowData1, WitnessData.read rowData2, WitnessData.read rowData3, WitnessData.read rowData4, WitnessData.read rowData5, WitnessData.read rowData6, WitnessData.read rowData7]

def exceptionCoeff (e : Fin 8) (i : ℕ) (n m : ℤ) : ℤ :=
  if i≤20 ∧ n.natAbs≤74 ∧ m.natAbs≤74 then
    (allRows[e.val]!)[(i*75+m.natAbs)*75+n.natAbs]!
  else 0

private def outTable (e : Fin 8) (i : ℕ) : Array ℤ :=
  Array.ofFn fun n : Fin (149*149) =>
    exceptionCoeff e i (((n.val%149:ℕ):ℤ)-74) (((n.val/149:ℕ):ℤ)-74)

private def defectDiff (e : Fin 8) (i : ℕ) : Expr :=
  (defectFormula i (actualJ e)).add (scalar (-1) (tableExpr (outTable e i)))

private theorem exceptionCheck :
    ∀ (e : Fin 8) (i : Fin 21),
      (defectDiff e i).sizeBound < (2:ℤ)^320 ∧ (defectDiff e i).packed 320 = 0 :=
  by native_decide

theorem exception_row_identity (e : Fin 8) (i : Fin 21) : (defectDiff e i).poly = 0 :=
  (defectDiff e i).zero_of_check 320 (exceptionCheck e i).1 (exceptionCheck e i).2

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
