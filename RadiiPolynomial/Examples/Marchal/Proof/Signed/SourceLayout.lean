import RadiiPolynomial.Examples.Marchal.Proof.Signed.HeadFormula

/-! Check the matrix time-row order against the archived author layout. -/

namespace RadiiPolynomial.Examples.Marchal.Internal.Residual

private def names : Array String :=
  #["a", "beta", "alpha", "u1", "u2", "u3", "v1", "v2", "v3", "w"]

def archivedLayout : Array (Fin 10 × ℤ) :=
  ((((include_str "../../data/replay/julia/head-inverse-layout.tsv").splitOn "\n").drop 1).filter
    (· ≠ "")).toArray.map fun line =>
    let cols := (line.splitOn "\t").toArray
    let j := (names.toList.idxOf cols[1]!) % 10
    (⟨j, Nat.mod_lt _ (by decide)⟩, cols[2]!.toInt?.getD 0)

theorem archivedLayout_eq : archivedLayout = layout := by native_decide

end RadiiPolynomial.Examples.Marchal.Internal.Residual
