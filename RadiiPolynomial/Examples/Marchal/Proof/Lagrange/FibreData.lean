import RadiiPolynomial.Examples.Marchal.Proof.Family.Observation

/-! The exact marked endpoint at frequency one. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Fourier
open RadiiPolynomial.Examples.Marchal
open Complex (I)
open scoped Matrix

noncomputable section
local instance : Fact (1 ≤ (sourceWeight : ℝ)) := ⟨by
  change (1:ℝ) ≤ 11/10; norm_num⟩

def endpointCos (k : ℤ) : FourierL1 sourceWeight :=
  (single k (1/2:ℂ)) + single (-k) (1/2:ℂ)

def endpointSin (k : ℤ) : FourierL1 sourceWeight :=
  (single k (-I/2)) + single (-k) (I/2)

def exactEndpointRows : Fin 10→FourierL1 sourceWeight :=
  ![0,0,0,(triangleRadius:ℂ) • endpointCos 2,(triangleRadius:ℂ) • endpointSin 2,
    endpointCos 1,(-2*(triangleRadius:ℂ)) • endpointSin 2, (2*(triangleRadius:ℂ)) • endpointCos 2,
    -endpointSin 1,single 0 ((triangleRadius:ℂ)^2)]

def exactEndpointFibre := WithLp.toLp 1 exactEndpointRows

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
