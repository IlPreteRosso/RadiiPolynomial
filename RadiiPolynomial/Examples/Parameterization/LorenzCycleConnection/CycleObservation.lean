import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.FourierState

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleNumbers

import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization

/-! Interpret the marked Fourier states in real physical time. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators
noncomputable section
/-- The finite matrix uses component-fast indexing, then Fourier mode, then
Taylor level. The last two coordinates are the frequency and Floquet exponent. -/
def slotOf (j : Fin dim) : Slot :=
  if j.val < 1206 then
    .mode ⟨j.val/603%2, Nat.mod_lt _ (by decide)⟩ ⟨j.val%3, Nat.mod_lt _ (by decide)⟩
      (((j.val/3%201:Nat):Int)-100)
  else if j.val=1206 then .frequency else .rate

def centerState (o : Label) : State :=
  ∑ i : Fin dim, lpOneAlg.single (slotOf i) ((coord (center o) i.val:ℂ)/(scale:ℂ))

abbrev stateCoeff (p : Slot) : State →L[ℂ] ℂ := lpOneAlg.coeffCLM p

abbrev Weighted (v : Slot → ℝ) [PosWeight v] := lpOneAlg Slot (WeightedScalar ℂ v)

def coeffRow {v : Slot → ℝ} [PosWeight v] (x : Weighted v) (n : Fin 2) (j : Fin 3) (k : ℤ) :=
  lpOneAlg.toRealSeq x (.mode n j k)

def omega (x : State) := (stateCoeff .frequency x).re
def exponentReal (x : State) := (stateCoeff .rate x).re
def motion (x : State) (n : Fin 2) (t : ℝ) (j : Fin 3) :=
  Fourier.realRealization (coeffRow x n j) (omega x*t)

def correctionRadius : Label → ℚ | .ab => 22/10^15 | .aab => 6/10^13
end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
