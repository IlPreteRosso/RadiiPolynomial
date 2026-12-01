import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.GaussianPacking

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartResidualDirect

/-! The signed Taylor–Fourier product uses a stride of 401. Since
the two Fourier input exponents lie in [0,200], the Fourier part
of a product never carries into the next Taylor exponent. -/
noncomputable section
set_option maxRecDepth 4096
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Packed
open Finset Polynomial
open scoped Polynomial

private def liftBlock (p : GPoly) : GPoly :=
  ⟨Polynomial.X^401*p.re,Polynomial.X^401*p.im⟩

private theorem eval_liftBlock (p : GPoly) :
    (liftBlock p).eval radix=(⟨radix^401,0⟩:GI)*p.eval radix := by
  ext <;> simp [liftBlock,GPoly.eval,Zsqrtd.re_mul,Zsqrtd.im_mul]

private theorem coeff_liftBlock (p : GPoly) (n : ℕ) :
    (liftBlock p).coeff n=if 401≤n then p.coeff (n-401) else 0 := by
  by_cases h : 401≤n
  · simp [liftBlock,GPoly.coeff,coeff_X_pow_mul',h]
  · simp [liftBlock,GPoly.coeff,coeff_X_pow_mul',h]
    rfl

def chartRow (data : Array GI) (j n : ℕ) : List GI :=
  (List.range 201).map fun k=>approx data n j ((k:ℤ)-100)

private theorem chartRow_nat (data : Array GI) (j n : ℕ) :
    chartRow data j n=(List.range 201).map (fun (k : ℕ)=>approx data n j ((k:ℤ)-100)) := by
  have h (l : List ℕ) :
      ((do let k ← l; pure (k:ℤ)).map fun k=>approx data n j (k-100)) =
        l.map (fun (k:ℕ)=>approx data n j ((k:ℤ)-100)) := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      change approx data n j ((k:ℤ)-100) :: _ = _
      rw [List.map_cons,←ih]
      rfl
  exact h _

private def blockChartPoly (data : Array GI) (j : ℕ) (orders : List ℕ) : GPoly :=
  orders.foldr (fun n p=> GPoly.ofList (chartRow data j n)+liftBlock p) (GPoly.ofList [])

def chartPoly (data : Array GI) (j : ℕ) : GPoly :=
  blockChartPoly data j (List.range 23)

private theorem eval_blockChartPoly (data : Array GI) (j : ℕ) (orders : List ℕ) :
    (blockChartPoly data j orders).eval radix =
      orders.foldr (fun n z=>packedTerm (chartRow data j n)+(⟨radix^401,0⟩:GI)*z) 0 := by
  induction orders with
  | nil => simp [blockChartPoly,GPoly.eval_ofList,packedTerm]
  | cons n orders ih =>
    change (GPoly.ofList (chartRow data j n)+liftBlock (blockChartPoly data j orders)).eval radix = _
    simp only [GPoly.eval_add,GPoly.eval_ofList,eval_liftBlock,ih,List.foldr_cons]

theorem eval_chartPoly (data : Array GI) (j : ℕ) :
    (chartPoly data j).eval radix=chartPacked data j := eval_blockChartPoly data j _

private theorem chartRow_lookup (data : Array GI) (j n p : ℕ) :
    (chartRow data j n)[p]?.getD 0=if p<201 then approx data n j ((p:ℤ)-100) else 0 := by
  rw [chartRow_nat,List.getElem?_map]
  by_cases h : p<201
  · rw [List.getElem?_eq_getElem (by simpa [List.length_range] using h)]
    simp [h,List.getElem_range]
  · rw [List.getElem?_eq_none (by simpa [List.length_range] using Nat.le_of_not_gt h)]
    simp [h]

private theorem coeff_blockChartPoly (data : Array GI) (j : ℕ) (orders : List ℕ) (p : ℕ) :
    (blockChartPoly data j orders).coeff p =
      match orders[p/401]? with
      | some n => (chartRow data j n)[p%401]?.getD 0
      | none => 0 := by
  induction orders generalizing p with
  | nil => rw [blockChartPoly,List.foldr_nil,GPoly.coeff_ofList]; rfl
  | cons n orders ih =>
    change (GPoly.ofList (chartRow data j n)+liftBlock (blockChartPoly data j orders)).coeff p = _
    rw [GPoly.coeff_add,GPoly.coeff_ofList,coeff_liftBlock]
    by_cases h : p<401
    · have h0 : p/401=0 := by omega
      have h1 : p%401=p := by omega
      simp [h0,h1,not_le_of_gt h]
    · have h0 : p/401=(p-401)/401+1 := by omega
      have h1 : p%401=(p-401)%401 := by omega
      have ht : (chartRow data j n)[p]?.getD 0=0 := by
        rw [chartRow_lookup,ite_eq_right (by omega : ¬p<201)]
      simp [ite_eq_left (Nat.le_of_not_gt h),ht,h0,h1,ih]

theorem coeff_chartPoly (data : Array GI) (j p : ℕ) :
    (chartPoly data j).coeff p =
      if p/401<23 ∧ p%401<201 then approx data (p/401) j ((((p%401):ℕ):ℤ)-100) else 0 := by
  unfold chartPoly
  rw [coeff_blockChartPoly]
  by_cases h : p/401<23
  · have hs : (List.range 23)[p/401]?=some (p/401) := by
      rw [List.getElem?_eq_getElem (by simpa [List.length_range] using h),List.getElem_range]
    rw [hs]
    simp [chartRow_lookup,h]
  · have hs : (List.range 23)[p/401]?=none := by
      rw [List.getElem?_eq_none (by simpa [List.length_range] using Nat.le_of_not_gt h)]
    rw [hs]
    simp [h]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
