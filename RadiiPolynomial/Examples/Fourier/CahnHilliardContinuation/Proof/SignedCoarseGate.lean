import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.PackedDerivative

/-! The same coarse defect budget as the octant computation, evaluated
here using the signed sums that occur directly in the Banach norms. -/
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open Finset

def spatialMultiplicity (j : ℕ) : ℤ := if j=0 then 1 else 2

def multiplierBox : Finset Grid :=
  {0} ×ˢ (Icc (-50:ℤ) 50 ×ˢ Icc (-50:ℤ) 50)

def signedMultiplierMass (j : ℤ) : ℚ :=
  ((∑ p ∈ multiplierBox, |derivativeCoeff j p.2.1 p.2.2| : ℤ) : ℚ)/derivativeDenom

def signedInverseNumerator (j : ℕ) (n : Grid) : ℤ :=
  inverseInt n.1.natAbs j n.2.1 n.2.2

def signedInverseMass (j : ℕ) : ℚ :=
  if j≤20 then
    ((∑ n ∈ modeBox, |signedInverseNumerator j n| : ℤ) : ℚ)/
      ((scale*spatialMultiplicity j:ℤ):ℚ)
  else (scale:ℚ)/(piSquareNum*(j:ℤ)^2)

def signedDiagNumerator (j : ℕ) (n : Grid) : ℤ :=
  (if n.1.natAbs=j ∧ n.2.1=0 ∧ n.2.2=0 then scale^2 else 0) +
    piSquareNum*(j:ℤ)^2*signedInverseNumerator j n

def signedDiagMass (j : ℕ) : ℚ :=
  if j≤20 then
    ((∑ n ∈ modeBox, |signedDiagNumerator j n| : ℤ) : ℚ)/
      ((scale^2*spatialMultiplicity j:ℤ):ℚ)
  else 0

def signedMultiplierMasses : Array ℚ :=
  Array.ofFn fun j : Fin 41 => signedMultiplierMass j.val

def signedLowInverseMasses : Array ℚ :=
  Array.ofFn fun j : Fin 21 => signedInverseMass j.val

def signedBAt (k : ℤ) : ℚ := signedMultiplierMasses[k.natAbs]?.getD 0

def signedAAt (k : ℕ) : ℚ :=
  if k≤20 then signedLowInverseMasses[k]! else (scale:ℚ)/(piSquareNum*(k:ℤ)^2)

def signedForcingMass (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (j+41),
    (spatialMultiplicity k:ℚ) * signedAAt k *
      (signedBAt ((k:ℤ)-j)+(if j=0 then 0 else signedBAt ((k:ℤ)+j)))

def signedCoarseDefect (j : ℕ) : ℚ :=
  signedDiagMass j + signedForcingMass j/(spatialMultiplicity j:ℚ)

theorem signedCoarseDefect_gate :
    ∀ j : Fin 61, j.val ∉ exceptions → signedCoarseDefect j≤3/10 := by native_decide

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
