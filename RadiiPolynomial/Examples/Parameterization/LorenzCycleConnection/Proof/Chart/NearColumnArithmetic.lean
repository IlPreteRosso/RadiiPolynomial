import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleMatrices

/-! Finite near column data in the form consumed by the norm proof.
Each charge is attached to the actual signed row offset. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

def NearClosureData (v : Array GI) (cs : Array ℕ) (n : ℕ) (upper : ℚ) : Prop :=
  ∀ j : Fin 3, ∀ k : Fin 401, nearClosed v cs n j ((k.val:ℤ)-200)≤upper

def NearClosure (o : Label) (n : ℕ) : Prop :=
  let v := center o
  let cs := allColumnMasses (inverseMatrix o n)
  NearClosureData v cs n (nearBound v cs n)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
