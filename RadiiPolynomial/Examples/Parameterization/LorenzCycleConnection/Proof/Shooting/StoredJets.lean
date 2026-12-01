import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.GeneratedJetTable

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FixedJetNumeric

/-! A finite integer witness indexed directly by node, jet, degree
and component. Each arithmetic gate reads the table by index. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

open FixedInterval

def storedEntries : Array FixedInterval := generatedEntries

private instance : Inhabited FixedInterval := ⟨⟨0,0⟩⟩

def stateSlot (wide : Bool) : Fin 5 := if wide then 1 else 0
def columnSlot (k : Fin 3) : Fin 5 := ⟨2+k.val, by omega⟩

def stored (j : Fin 160) (s : Fin 5) (n : ℕ) (i : Fin 3) : FixedInterval :=
  if n≤jetDegree then storedEntries[((5*j.val+s.val)*(jetDegree+1)+n)*3+i.val]!
  else ⟨0,0⟩

def sameEnds (x y : FixedInterval) : Prop := x.lo=y.lo ∧ x.hi=y.hi
instance (x y : FixedInterval) : Decidable (sameEnds x y) :=
  inferInstanceAs (Decidable (x.lo=y.lo ∧ x.hi=y.hi))

theorem eq_of_sameEnds {x y : FixedInterval} (h : sameEnds x y) : x=y := by
  cases x; cases y
  cases h.1; cases h.2
  rfl

def stateRowRec (j : Fin 160) (wide : Bool) (n : ℕ) (i : Fin 3) : FixedInterval :=
  mul (mul (intTime wide) (point (1/((n:ℚ)+1))))
    (fieldCoeff art (stored j (stateSlot wide)) n i)

def varRowRec (j : Fin 160) (k : Fin 3) (n : ℕ) (i : Fin 3) : FixedInterval :=
  mul (mul (intTime true) (point (1/((n:ℚ)+1))))
    (variationCoeff art (stored j (stateSlot true)) (stored j (columnSlot k)) n i)

def storedEndpoint (j : Fin 160) (slot : Fin 5) (i : Fin 3) : QInterval :=
  (art.sum (jetDegree+1) (fun n => stored j slot n i)).toQ

def storedPolyMass (j : Fin 160) (l : Fin 5) (i : Fin 3) : ℤ :=
  ∑ n ∈ Finset.range (jetDegree+1), (stored j l n i).mag

def storedStateMass (j : Fin 160) (wide : Bool) (i : Fin 3) : ℤ :=
  ∑ n ∈ Finset.Icc jetDegree (2*jetDegree),
    (mul (intTime wide) (fieldCoeff art (stored j (stateSlot wide)) n i)).mag

def storedVarMass (j : Fin 160) (k i : Fin 3) : ℤ :=
  ∑ n ∈ Finset.Icc jetDegree (2*jetDegree), (mul (intTime true)
    (variationCoeff art (stored j (stateSlot true)) (stored j (columnSlot k)) n i)).mag

def StoredStateOK (j : Fin 160) (wide : Bool) : Prop :=
  ∀ i : Fin 3,
    sameEnds (stored j (stateSlot wide) 0 i) (ofQ (initialBox j wide i)) ∧
    (∀ n : Fin 20, sameEnds (stored j (stateSlot wide) (n.val+1) i) (stateRowRec j wide n i)) ∧
    storedPolyMass j (stateSlot wide) i ≤ 42*scale ∧
    10^17*storedStateMass j wide i ≤ scale

def StoredVarOK (j : Fin 160) (k : Fin 3) : Prop :=
  ∀ i : Fin 3,
    sameEnds (stored j (columnSlot k) 0 i) (point (if i=k then 1 else 0)) ∧
    (∀ n : Fin 20, sameEnds (stored j (columnSlot k) (n.val+1) i) (varRowRec j k n i)) ∧
    storedPolyMass j (columnSlot k) i ≤ 2*scale ∧
    10^17*storedVarMass j k i ≤ scale

instance (j : Fin 160) (wide : Bool) : Decidable (StoredStateOK j wide) := by
  unfold StoredStateOK
  infer_instance

instance (j : Fin 160) (k : Fin 3) : Decidable (StoredVarOK j k) := by
  unfold StoredVarOK
  infer_instance

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
