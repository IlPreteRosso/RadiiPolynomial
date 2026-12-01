import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CellOperator

noncomputable section
open MeasureTheory Set ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

open RadiiPolynomial.Examples.Fourier.WhithamSolitary
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph

def cellLiftSymbol (m : GraphModel) (d : ℝ) (n : ℕ) : ℝ :=
  1 + m.lift * (cellFrequency d n)^2

def cellLinearSymbol (m : GraphModel) (d : ℝ) (n : ℕ) : ℝ :=
  (whithamSymbol m.surfaceTension (cellFrequency d n) - m.speed) * cellLiftSymbol m d n

def storedCenter (p : WaveData) (n : ℕ) : ℝ :=
  if h : n < p.order+1 then (p.projected ⟨n,h⟩ : ℝ) else 0

/-- Bilateral convolution in cosine storage. Input mode 0 has no negative
copy, so only a positive input column has the second summand. -/
def centerMulRow (p : WaveData) (i j : ℕ) : ℝ :=
  2 * (storedCenter p (Int.natAbs ((i : ℤ)-j)) + if j = 0 then 0 else storedCenter p (i+j))

/-- The finite compression of I + Λν DG(u₀) L⁻¹ Λν⁻¹, in coordinates
with unit Euclidean masses. Formula agrees with the replay's DG*Linv. -/
def finiteReference (m : GraphModel) (p : WaveData) :
    Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℝ :=
  fun i j => (if i = j then 1 else 0) +
    (modeMass i.val / modeMass j.val) *
      cellLiftSymbol m (p.halfWidth : ℝ) i.val * centerMulRow p i.val j.val /
      cellLinearSymbol m (p.halfWidth : ℝ) j.val

def finiteDefect (m : GraphModel) (p : WaveData)
    (U : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) : ℝ :=
  ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (p.order+1))) -
    (matrixCLM (normalizedMatrix U)).comp (matrixCLM (finiteReference m p))‖

def gravityPreconditioner : GraphState →L[ℝ] GraphState :=
  graphPreconditioner (-1) (d := (gravity.halfWidth : ℝ)) (by change (0 : ℝ) < 50; norm_num)
    gravityMatrix (fun i => (gravityTail i : ℝ))

def capillaryPreconditioner : GraphState →L[ℝ] GraphState :=
  graphPreconditioner 1 (d := (capillary.halfWidth : ℝ)) (by change (0 : ℝ) < 100; norm_num)
    capillaryMatrix (fun i => (capillaryTail i : ℝ))

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
