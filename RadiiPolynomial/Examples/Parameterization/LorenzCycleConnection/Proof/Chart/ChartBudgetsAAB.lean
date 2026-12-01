import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget

theorem AAB_trace_budgets :
    valueBudget .aab ≤ allowedValue .aab ∧ derivativeBudget .aab ≤ allowedDerivative .aab := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
