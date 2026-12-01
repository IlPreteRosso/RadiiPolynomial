import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Numbers

/-!
Scalar certificate checks for the input triples from the replicated Julia solver.
The endpoint combines these scalar checks with bounds on the real-line operators.
-/

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary

structure RadiusBudget where
  residual : ℚ
  derivativeDefect : ℚ
  derivativeVariation : ℚ
  radius : ℚ

def RadiusBudget.passes (data : RadiusBudget) : Prop :=
  let ⟨Y,Z,K,r⟩ := data
  Y + Z*r + K*r^2/2 < r ∧ Z + K*r < 1

def gravityReplayBudget : RadiusBudget :=
  ⟨41910801470851558410677029701 / 2722258935367507707706996859454145691648, 196943513868284238072955542463 / 2535301200456458802993406410752, 461155111241501 / 137438953472, 3 / 10000000⟩

def capillaryReplayBudget : RadiusBudget :=
  ⟨177655518906824431060691585323 / 5444517870735015415413993718908291383296, 607850984597536339437558420285 / 5070602400912917605986812821504, 1864238501191883 / 2199023255552, 3 / 2500000⟩

end RadiiPolynomial.Examples.Fourier.WhithamSolitary
