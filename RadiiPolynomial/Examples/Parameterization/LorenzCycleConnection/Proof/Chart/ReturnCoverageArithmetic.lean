import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleCapData

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle

def absRateLo (o : Label) : ℚ := (exponent (center o)).natAbs/(scale:ℚ)-rho o
def absRateHi (o : Label) : ℚ := (exponent (center o)).natAbs/(scale:ℚ)+rho o
def fieldBound (o : Label) : ℚ := centerMass (center o)+2*rho o

def gap (o : Label) (n : ℕ) : ℚ := n*absRateLo o-fieldBound o
def shiftCost (o : Label) (n : ℕ) (anchor : ℕ×ℚ) : ℚ :=
  ((n:ℤ)-(anchor.1:ℤ)).natAbs*absRateHi o*anchor.2

def AnalyticCheck (o : Label) (n : ℕ) (cap : ℚ) : Prop :=
  0<gap o n ∧ 1/gap o n≤cap

instance (o : Label) (n : ℕ) (cap : ℚ) : Decidable (AnalyticCheck o n cap) := by
  unfold AnalyticCheck; infer_instance

def WitnessCheck (o : Label) (n : ℕ) (anchor : ℕ×ℚ) : Prop :=
  0≤anchor.2 ∧ shiftCost o n anchor<1 ∧ anchor.2/(1-shiftCost o n anchor)≤returnCap o n

instance (o : Label) (n : ℕ) (anchor : ℕ×ℚ) : Decidable (WitnessCheck o n anchor) := by
  unfold WitnessCheck; infer_instance

def Coverage (o : Label) : Prop :=
  0<absRateLo o ∧ 0≤fieldBound o ∧
  AnalyticCheck o (cutoff o+1) (tailCap o) ∧
    ∀ n : Fin (cutoff o+1), 2≤n.val →
      AnalyticCheck o n.val (returnCap o n.val) ∨
       ∃ g : Fin (sampleCaps o).length, WitnessCheck o n.val (sampleCaps o)[g.val]

instance (o : Label) : Decidable (Coverage o) := by
  unfold Coverage; infer_instance

theorem AB_cover : Coverage .ab := by native_decide
theorem AAB_cover : Coverage .aab := by native_decide

theorem cover (o : Label) : Coverage o := by
  cases o
  · exact AB_cover
  · exact AAB_cover

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
