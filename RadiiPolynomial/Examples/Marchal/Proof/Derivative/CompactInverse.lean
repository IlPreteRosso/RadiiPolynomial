import RadiiPolynomial.Examples.Marchal.Proof.Derivative.PackedAction
import RadiiPolynomial.Examples.Marchal.Proof.Signed.MatrixBudget

/-! The exact Q52 inverse entries and the signed diagonal correction. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.PackedGamma
open RadiiPolynomial.PackedPolynomial
open scoped BigOperators

abbrev returnGrid : ℕ := 2^52
abbrev nearColumnCount : ℕ := 566

def quantize (z : ℤ) (den : ℕ) : ℤ :=
  (2*(returnGrid:ℤ)*z+(den:ℤ))/(2*(den:ℤ))

def roundComplex (z : ℤ×ℤ) (den : ℕ) : ℤ×ℤ :=
  (quantize z.1 den,quantize z.2 den)

def compactInverse (group : Array (ℤ×ℤ)) (r j : ℕ) : CExpr :=
  let a := Array.ofFn (fun n : Fin 41 =>
    roundComplex group[(r*activeRows+j)*21+((n.val:ℤ)-20).natAbs]! scaleNat)
  witnessExpr a

def identityOffset (isDiagonal : Bool) : CExpr :=
  if isDiagonal then ⟨.shift 120 (.const (-((returnGrid:ℤ)^2))),.const 0⟩
  else ⟨.const 0,.const 0⟩

end RadiiPolynomial.Examples.Marchal.Internal.Validation
