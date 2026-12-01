import RadiiPolynomial.Examples.Marchal.Proof.Derivative.NumericalHead

/-! Parsing face for the compact inverse coefficients. Each data shard is
checked against the canonical archived inverse before it is used. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma

def scaleInverseGrid (entries : Array (ℤ×ℤ)) : Array (ℤ×ℤ) :=
  entries.map (fun p => roundComplex p scaleNat)

theorem roundComplex_zero : roundComplex (0,0) scaleNat = (0,0) := by
  norm_num [roundComplex,quantize,scaleNat]

private theorem scaledGrid_at (entries : Array (ℤ×ℤ)) (i : ℕ) :
    (scaleInverseGrid entries)[i]! = roundComplex entries[i]! scaleNat := by
  by_cases h : i < entries.size
  · simp [scaleInverseGrid,h]
  · simp [scaleInverseGrid,h]
    change (0,0) = roundComplex (0,0) scaleNat
    exact roundComplex_zero.symm

def directGridPacked (data : Array (ℤ×ℤ)) (r j : ℕ) : PackedComplex :=
  let a := Array.ofFn (fun n : Fin 41 =>
    data[(r*activeRows+j)*21+((n.val:ℤ)-20).natAbs]!)
  packWitness a

theorem directGridPacked_eq (e : Array (ℤ×ℤ)) (r j : ℕ) :
    directGridPacked (scaleInverseGrid e) r j = packedInverse e r j := by
  unfold directGridPacked packedInverse
  let f (n : Fin 41) := (scaleInverseGrid e)[(r*activeRows+j)*21+((n.val:ℤ)-20).natAbs]!
  let g (n : Fin 41) := roundComplex e[(r*activeRows+j)*21+((n.val:ℤ)-20).natAbs]! scaleNat
  have h : f=g := funext fun n => scaledGrid_at e _
  exact congrArg (fun k : Fin 41 → ℤ×ℤ => packWitness (Array.ofFn k)) h

end RadiiPolynomial.Examples.Marchal.Internal.Validation
