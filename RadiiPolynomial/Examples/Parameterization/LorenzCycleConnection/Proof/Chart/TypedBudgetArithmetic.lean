import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

/-! Arithmetic inequalities in the exact pointwise form consumed by
the Taylor error and forcing majorants. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

def readCap (a : Array ℚ) (n : ℕ) : ℚ := a[n]?.getD 0

def rationalLead (o : Label) (C : Array ℚ) (n : ℕ) : ℚ :=
  if 0<n ∧ n≤cutoff o then readCap C n+errorCap o n else 0

def rationalForce (o : Label) (C : Array ℚ) (n : ℕ) : ℚ :=
  ∑ q∈antidiagonal n,rationalLead o C q.1*rationalLead o C q.2

def rationalLeadTotal (o : Label) (C : Array ℚ) : ℚ :=
  ∑ n ∈ range (cutoff o+1),rationalLead o C n

def rationalTailForcing (o : Label) (C : Array ℚ) : ℚ :=
  ∑ n ∈ range (2*cutoff o+1),
    if cutoff o<n then rationalForce o C n else 0

def rationalErrorCross (o : Label) (C : Array ℚ) (n : ℕ) : ℚ :=
  ∑ q∈antidiagonal n,
    if 0<q.1 ∧ 0<q.2 then
      errorCap o q.1*readCap C q.2 + readCap C q.1*errorCap o q.2 + errorCap o q.1*errorCap o q.2
    else 0

def rationalNormResidual (o : Label) (C D Y : Array ℚ) (n : ℕ) : ℚ :=
  readCap Y n+rho o*(readCap D n+(n+2:ℕ)*readCap C n)

def ChartRecurrenceGateInput (o : Label) (C D Y : Array ℚ) : Prop :=
  let E := errorCap o
  let N := cutoff o
  let R := tailRadius o
  let G := tailCap o
  let L := rationalLeadTotal o C
  let F := rationalTailForcing o C
  rho o≤E 0 ∧ rho o≤E 1 ∧ 0≤R ∧ 0≤G ∧ 0≤L ∧
  G*(F+2*L*R+R^2)≤R ∧
    ∀ n : Fin (N+1), 0≤returnCap o n.val ∧
      (2≤n.val → returnCap o n.val * (rationalNormResidual o C D Y n.val+
        rationalErrorCross o C n.val)≤E n.val)

instance (o : Label) (C D Y : Array ℚ) : Decidable (ChartRecurrenceGateInput o C D Y) := by
  unfold ChartRecurrenceGateInput
  infer_instance

def ChartRecurrenceGate (o : Label) : Prop :=
  ChartRecurrenceGateInput o (masses o 0) (masses o 1) (residualBudgets o)

instance (o : Label) : Decidable (ChartRecurrenceGate o) :=
  inferInstanceAs (Decidable (ChartRecurrenceGateInput o (masses o 0) (masses o 1) (residualBudgets o)))

theorem typed_gate_AB : ChartRecurrenceGate .ab := by native_decide
theorem typed_gate_AAB : ChartRecurrenceGate .aab := by native_decide

theorem typed_gate (o : Label) : ChartRecurrenceGate o := by
  cases o
  · exact typed_gate_AB
  · exact typed_gate_AAB

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
