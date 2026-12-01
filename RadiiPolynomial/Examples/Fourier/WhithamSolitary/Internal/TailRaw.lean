import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailGridCheck
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

/-- The signed raw QP entry before cosine normalization. The sign of the
matrix I−BD is the negative of this value at a high output. -/
def boundaryValue (w : WaveCase) (i j : ℕ) : ℝ :=
  let p:=tailPacket w
  let T:=boundaryNumerators p i j
  ((T.1:ℝ)+2*((T.2.1:ℝ)+alpha (caseModel w) w.data*(T.2.2:ℝ))/
    cellLinearSymbol (caseModel w) w.data.halfWidth j)/(p.den:ℝ)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
