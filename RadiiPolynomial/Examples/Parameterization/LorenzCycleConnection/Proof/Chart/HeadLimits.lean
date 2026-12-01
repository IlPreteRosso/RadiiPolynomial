import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadNumeric

/-! The column, near, far and perturbation budgets for one indexed
homological inverse. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def columnMass (a : Array (Array GI)) (j : Key) : ℕ :=
  ∑ i : Key, up (mode i.val)*exactCap (entryAt a i.val j.val)

def allColumnMasses (a : Array (Array GI)) : Array ℕ :=
  Array.ofFn (columnMass a)

def compMass (v : Array GI) (j : Fin 3) : ℕ :=
  ∑ k : Width, ∑ i : Fin 3,
    up ((k.val:ℤ)-100)*exactCap (opNumerator v i.val j.val ((k.val:ℤ)-100))

def centerMass (v : Array GI) : ℚ :=
  ((List.ofFn (compMass v)).foldl max 0:ℚ)/(3*massGrid*scale:ℕ)

def denomLower (v : Array GI) (n : ℕ) : ℕ :=
  max ((frequency v).natAbs*101) ((exponent v).natAbs*n)

def maxRatio (cs : Array ℕ) (factor : Key→ℕ) : ℚ :=
  ((List.ofFn fun j : Key => (cs[j.val]!*factor j:ℕ)/(qDen*down (mode j.val):ℕ) : List ℚ)).foldl max 0

def midBound (cs : Array ℕ) (v :Array GI) : ℚ :=
  max (maxRatio cs (fun _=>1)) ((scale:ℚ)/((frequency v).natAbs*101:ℕ))

def derivBound (cs : Array ℕ) (v : Array GI) : ℚ :=
  max (maxRatio cs (fun j=> (mode j.val).natAbs)) ((scale:ℚ)/(frequency v).natAbs)

def tailDivisorBound (v : Array GI) (n : ℕ) : ℚ := (scale:ℚ)/denomLower v n

def farBound (v : Array GI) (n : ℕ) : ℚ := centerMass v * tailDivisorBound v n

def nearOutputTail (v : Array GI) (j : Fin 3) (k : ℤ) (i : Fin 3) (q : Width) : ℕ :=
  let m := (q.val:ℤ)-100
  let p := k+m
  if 100<p.natAbs then
    up p*exactCap (opNumerator v i.val j.val m) else 0

def nearOutputHead (v : Array GI) (cs : Array ℕ) (j : Fin 3) (k : ℤ)
    (i : Fin 3) (q : Width) : ℕ :=
  let m := (q.val:ℤ)-100
  let p := k+m
  if 100<p.natAbs then 0
  else if 100<k.natAbs then cs[key i.val (p+100).toNat]!*exactCap (opNumerator v i.val j.val m)
  else 0

def nearClosed (v : Array GI) (cs : Array ℕ) (n : ℕ) (j : Fin 3) (k : ℤ) : ℚ :=
  (((∑ l : Width, ∑ i : Fin 3, nearOutputTail v j k i l:ℕ):ℚ)*tailDivisorBound v n+
    ((∑ l : Width, ∑ i : Fin 3, nearOutputHead v cs j k i l:ℕ):ℚ)/qDen)/
      ((down k*3*scale:ℕ):ℚ)

def nearBound (v : Array GI) (cs : Array ℕ) (n : ℕ) : ℚ :=
  ((List.finRange 401).flatMap fun k =>
    (List.finRange 3).map fun j => nearClosed v cs n j ((k.val:ℤ)-200)).foldl max 0

def headBound (ms : Array ℕ) : ℚ :=
  (List.ofFn (finiteHeadMassRatio ms)).foldl max 0

def rho (o : Label) : ℚ := match o with
  | .ab => 22/10^15
  | .aab => 6/10^13

def assembledBound (o : Label) (n : ℕ) (a : Array (Array GI)) : ℚ × ℚ :=
  let v := center o
  let c := allColumnMasses a
  let p := midBound c v
  let r := derivBound c v
  let q := headBound (headMasses a v n)+max (farBound v n) (nearBound v c n)+
    rho o*(r+(n+2:ℕ)*p)
  (q,p/(1-q))

def AB2bounds : ℚ×ℚ := assembledBound .ab 2 sampleAB2

theorem AB2_return_pass : AB2bounds.1 < 1 ∧ AB2bounds.2 ≤ 7726429959/10^9 := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
