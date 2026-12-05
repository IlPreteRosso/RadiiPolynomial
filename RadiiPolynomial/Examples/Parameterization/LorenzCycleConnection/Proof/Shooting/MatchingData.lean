import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.ShootingNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.MatchingMatrix

/-! Frozen data for the 160-segment AB-to-AAB shooting problem.
The archived binary64 matrix and nodes are lifted exactly to denominator 2^104. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

def matrixEntries : Array ℤ :=
  (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.binary64Grid104 (include_str "data"/"A.b64")).getD #[]

def matrixInt (i j : Index) : ℤ := matrixEntries[483*j.val+i.val]!

noncomputable def archivedPreconditioner : Coordinates →L[ℝ] Coordinates :=
  matrixOperator (decodedMatrix matrixInt matrixDenom)

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
