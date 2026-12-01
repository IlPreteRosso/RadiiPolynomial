import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.ShootingNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingMatrix

/-! Frozen data for the 160-segment AB-to-AAB shooting problem.
The archived binary64 matrix and nodes are lifted exactly to denominator 2^104. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

def matrixEntries : Array ℤ :=
  (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.binary64Grid104 (include_str "data"/"A.b64")).getD #[]

private def pair (s : String) : ℕ × ℤ :=
  match s.splitOn " " with
  | [i,v] => (i.toNat?.getD 0, v.toInt?.getD 0)
  | _ => (0,0)

private def witnessEntries : Array (ℕ × ℤ) :=
  (((include_str "data"/"Brows.txt").splitOn "\n").filter (· ≠ "")).toArray.map pair

def witnessDenom : ℤ := 2^42

def matrixInt (i j : Index) : ℤ := matrixEntries[483*j.val+i.val]!

def witnessRow (i : Index) (l : Fin 5) : Index × ℤ :=
  let w := witnessEntries[5*i.val+l.val]!
  (Fin.ofNat 483 w.1, w.2)

noncomputable def archivedPreconditioner : Coordinates →L[ℝ] Coordinates :=
  matrixOperator (decodedMatrix matrixInt matrixDenom)

private theorem finite_inverse_gate :
    ∀ i : Index, (10^6 : ℤ) *
      (∑ j : Index, |integerDefect matrixInt witnessRow matrixDenom witnessDenom i j|)
      ≤ matrixDenom*witnessDenom := by
  native_decide

theorem archivedPreconditioner_injective : Function.Injective archivedPreconditioner :=
  decoded_injective_of_defect matrixInt witnessRow matrixDenom witnessDenom (10^6)
    (by norm_num [matrixDenom]) (by norm_num [witnessDenom]) (by norm_num) finite_inverse_gate

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
