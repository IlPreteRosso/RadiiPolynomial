import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Std

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
def coord (a : Array GaussianInt) (k : Nat) : GaussianInt := a[k]?.getD 0

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
abbrev GI := GaussianInt

inductive Label | ab | aab deriving DecidableEq,Repr
def dim : Nat := 1208
def scale : Nat := 2^80
def parseCenter (s : String) : Option (Array GI) := do
  let mut xs := #[]
  for line in s.lines do
    let [a,b] := line.toString.splitOn " " | return ← none
    xs := xs.push ⟨←a.toInt?,←b.toInt?⟩
  return xs

def centerResult : Label → Option (Array GI)
  | .ab => parseCenter (include_str "ab.center")
  | .aab => parseCenter (include_str "aab.center")
def center (o : Label) := (centerResult o).getD #[]
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
