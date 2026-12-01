import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.FixedJetNumeric

/-! Evaluate each state and variation coefficient once. The numerically
certified jet recurrence checks the resulting table. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
open FixedInterval

private instance : Inhabited FixedInterval := ⟨⟨0,0⟩⟩
private abbrev Jet := Array (Array FixedInterval)

@[inline] private def row (v : Jet) (n : Nat) (i : Fin 3) : FixedInterval :=
  (v[n]!)[i.val]!

private def rowArray (f : Fin 3 → FixedInterval) : Array FixedInterval :=
  #[f 0, f 1, f 2]

private def stateRows (j : Fin 160) (wide : Bool) : Jet := Id.run do
  let time := intTime wide
  let mut v := #[rowArray (fun i => ofQ (initialBox j wide i))]
  for n in [:jetDegree] do
    let factor := mul time (point (1/((n:ℚ)+1)))
    let c := fieldCoeff art (row v) n
    v := v.push (rowArray (fun i => mul factor (c i)))
  return v

private def varRows (state : Jet) (k : Fin 3) : Jet := Id.run do
  let time := intTime true
  let mut v := #[rowArray (fun i => point (if i=k then 1 else 0))]
  for n in [:jetDegree] do
    let factor := mul time (point (1/((n:ℚ)+1)))
    let c := variationCoeff art (row state) (row v) n
    v := v.push (rowArray (fun i => mul factor (c i)))
  return v

def generatedEntries : Array FixedInterval := Id.run do
  let mut entries := #[]
  for j in List.finRange 160 do
    let narrow := stateRows j false
    let wide := stateRows j true
    for jet in #[narrow, wide, varRows wide 0, varRows wide 1, varRows wide 2] do
      for coeff in jet do
        for a in coeff do
          entries := entries.push a
  return entries

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
