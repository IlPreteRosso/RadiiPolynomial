import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartBudgetArithmetic

/-! A direct signed antidiagonal expression for the chart products.
The certified packed backend can be compared with this expression
on the actual numerical data. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

def directChartProduct (a : Array GI) (j n : ℕ) (k : ℤ) : GI :=
  ∑ t ∈ Icc (n-22) (min n 22),
    ∑ m ∈ Icc (max (-100) (k-100)) (min 100 (k+100)),
      approx a t 0 m * approx a (n-t) j (k-m)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
