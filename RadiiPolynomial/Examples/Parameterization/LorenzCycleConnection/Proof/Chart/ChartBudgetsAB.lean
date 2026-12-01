import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget

theorem AB_trace_budgets :
    valueBudget .ab ≤ allowedValue .ab ∧ derivativeBudget .ab ≤ allowedDerivative .ab := by
  native_decide

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
