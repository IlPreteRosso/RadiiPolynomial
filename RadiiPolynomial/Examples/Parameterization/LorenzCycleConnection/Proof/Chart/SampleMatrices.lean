import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleCapData

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB2

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB3

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB4

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB5

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB6

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB7

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAAB8

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB10

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB11

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB12

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB13

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB14

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB15

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB17

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB20

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB24

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB3

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB31

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB4

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB42

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB5

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB6

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB60

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB7

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB8

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartSampleAB9

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
set_option maxRecDepth 8192
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget

structure ArchivedSample (o : Label) where
  order : ℕ
  matrix : Array (Array GI)
  cap : ℚ
  checked : (assembledBound o order matrix).1<1 ∧ (assembledBound o order matrix).2≤cap

def sampleRecordAB2 : ArchivedSample .ab :=
  ⟨2,sampleAB2,7726429959/1000000000,AB2_return_pass⟩
def sampleRecordAB3 : ArchivedSample .ab :=
  ⟨3,matrixAB3,439199281/100000000,checkedAB3⟩
def sampleRecordAB4 : ArchivedSample .ab :=
  ⟨4,matrixAB4,2976942989/1000000000,checkedAB4⟩
def sampleRecordAB5 : ArchivedSample .ab :=
  ⟨5,matrixAB5,2130263479/1000000000,checkedAB5⟩
def sampleRecordAB6 : ArchivedSample .ab :=
  ⟨6,matrixAB6,1572715309/1000000000,checkedAB6⟩
def sampleRecordAB7 : ArchivedSample .ab :=
  ⟨7,matrixAB7,238162423/200000000,checkedAB7⟩
def sampleRecordAB8 : ArchivedSample .ab :=
  ⟨8,matrixAB8,230715791/250000000,checkedAB8⟩
def sampleRecordAB9 : ArchivedSample .ab :=
  ⟨9,matrixAB9,365563939/500000000,checkedAB9⟩
def sampleRecordAB10 : ArchivedSample .ab :=
  ⟨10,matrixAB10,59135863/100000000,checkedAB10⟩
def sampleRecordAB11 : ArchivedSample .ab :=
  ⟨11,matrixAB11,487593489/1000000000,checkedAB11⟩
def sampleRecordAB12 : ArchivedSample .ab :=
  ⟨12,matrixAB12,409155903/1000000000,checkedAB12⟩
def sampleRecordAB13 : ArchivedSample .ab :=
  ⟨13,matrixAB13,348807911/1000000000,checkedAB13⟩
def sampleRecordAB14 : ArchivedSample .ab :=
  ⟨14,matrixAB14,3769733/12500000,checkedAB14⟩
def sampleRecordAB15 : ArchivedSample .ab :=
  ⟨15,matrixAB15,132004663/500000000,checkedAB15⟩
def sampleRecordAB17 : ArchivedSample .ab :=
  ⟨17,matrixAB17,20879411/100000000,checkedAB17⟩
def sampleRecordAB20 : ArchivedSample .ab :=
  ⟨20,matrixAB20,78025483/500000000,checkedAB20⟩
def sampleRecordAB24 : ArchivedSample .ab :=
  ⟨24,matrixAB24,114483691/1000000000,checkedAB24⟩
def sampleRecordAB31 : ArchivedSample .ab :=
  ⟨31,matrixAB31,77104671/1000000000,checkedAB31⟩
def sampleRecordAB42 : ArchivedSample .ab :=
  ⟨42,matrixAB42,1246671/25000000,checkedAB42⟩
def sampleRecordAB60 : ArchivedSample .ab :=
  ⟨60,matrixAB60,15305511/500000000,checkedAB60⟩
def sampleRecordAAB2 : ArchivedSample .aab :=
  ⟨2,matrixAAB2,325293827/1000000000,checkedAAB2⟩
def sampleRecordAAB3 : ArchivedSample .aab :=
  ⟨3,matrixAAB3,31733493/250000000,checkedAAB3⟩
def sampleRecordAAB4 : ArchivedSample .aab :=
  ⟨4,matrixAAB4,72132581/1000000000,checkedAAB4⟩
def sampleRecordAAB5 : ArchivedSample .aab :=
  ⟨5,matrixAAB5,48329979/1000000000,checkedAAB5⟩
def sampleRecordAAB6 : ArchivedSample .aab :=
  ⟨6,matrixAAB6,22217/625000,checkedAAB6⟩
def sampleRecordAAB7 : ArchivedSample .aab :=
  ⟨7,matrixAAB7,27754867/1000000000,checkedAAB7⟩
def sampleRecordAAB8 : ArchivedSample .aab :=
  ⟨8,matrixAAB8,22584603/1000000000,checkedAAB8⟩

def sampleRecords (o : Label) : List (ArchivedSample o) :=
  match o with
  | .ab => [
    sampleRecordAB2, sampleRecordAB3, sampleRecordAB4, sampleRecordAB5, sampleRecordAB6, sampleRecordAB7, sampleRecordAB8, sampleRecordAB9, sampleRecordAB10, sampleRecordAB11, sampleRecordAB12, sampleRecordAB13, sampleRecordAB14, sampleRecordAB15, sampleRecordAB17, sampleRecordAB20, sampleRecordAB24, sampleRecordAB31, sampleRecordAB42, sampleRecordAB60]
  | .aab => [
    sampleRecordAAB2, sampleRecordAAB3, sampleRecordAAB4, sampleRecordAAB5, sampleRecordAAB6, sampleRecordAAB7, sampleRecordAAB8]

def lookupSample (o : Label) (n : ℕ) : Option (ArchivedSample o) :=
  (sampleRecords o).find? (fun x=>x.order==n)

def inverseMatrix (o : Label) (n : ℕ) : Array (Array GI) :=
  ((lookupSample o n).map ArchivedSample.matrix).getD #[]

private theorem checked_lookup : ∀ (o : Label) (j : Fin (sampleCaps o).length),
    let p := (sampleCaps o)[j.val]
    ((lookupSample o p.1).map ArchivedSample.cap) = some p.2 := by
  intro o
  cases o <;> native_decide

theorem all_sample_bounds (o : Label) (p : ℕ×ℚ) (hp : p∈sampleCaps o) :
    (assembledBound o p.1 (inverseMatrix o p.1)).1<1 ∧
    (assembledBound o p.1 (inverseMatrix o p.1)).2≤p.2 := by
  obtain ⟨j,hj',hj⟩ := List.mem_iff_getElem.mp hp
  have hh := checked_lookup o ⟨j,hj'⟩
  dsimp only at hh
  rw [hj] at hh
  unfold inverseMatrix
  cases he : lookupSample o p.1 with
  | none => simp [he] at hh
  | some R =>
    have hcap : R.cap=p.2 := by simpa [he] using hh
    have hord : R.order=p.1 := by
      have hF := List.find?_some (show (sampleRecords o).find? (fun x=>x.order==p.1)=some R from he)
      exact beq_iff_eq.mp hF
    simp only [Option.map_some,Option.getD_some]
    rw [←hord,←hcap]
    exact R.checked

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
