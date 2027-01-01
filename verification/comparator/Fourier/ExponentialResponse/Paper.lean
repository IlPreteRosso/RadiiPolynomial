import RadiiPolynomial.Examples.Fourier.Exponential.Analytic

/-!
# Data for a linear response problem

Start with the existing certified zero of the symmetrized slab equation.
The head contains the indices from −10 to 10. The projection acts on
the returned forcing, before the solve. No response theorem is imported.
-/

noncomputable section
namespace SlabResponseCheck
open FourierExponential RadiiPolynomial

abbrev X := FourierExponential.X
def D := DFtil uTilde
def Λ := Family.Lam ν₆₅
def M := Aop.comp D
def B := Aop.comp Λ
def C := M.inverse.comp ((lpOneAlg.headProj (𝕜 := ℂ) H).comp B)

end SlabResponseCheck
end
