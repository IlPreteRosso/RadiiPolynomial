import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.BinaryData
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CompactChecks
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-! The finite inverse matrices use the decoded dyadic grid. -/

noncomputable section
open scoped Matrix

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

def gravityMatrix : Matrix (Fin 801) (Fin 801) ℚ :=
  WhithamCompact.matrix WhithamCompact.gravityNums 801 801

def capillaryMatrix : Matrix (Fin 501) (Fin 501) ℚ :=
  WhithamCompact.matrix WhithamCompact.capillaryNums 501 501

def gravityTail (i : Fin 801) : ℚ :=
  (gravityTailNum[i.val]! : ℚ) / gravityTailDen

def capillaryTail (i : Fin 501) : ℚ := if i.val = 0 then 1 else 0

def modeMass (k : ℕ) : ℝ :=
  Real.sqrt (if k = 0 then 1 else 2)

theorem modeMass_pos (k : ℕ) : 0 < modeMass k := by
  unfold modeMass
  split_ifs <;> positivity

def normalizedMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => modeMass i.val * (M i j : ℝ) / modeMass j.val

def matrixCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
