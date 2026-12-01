import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact data at the Lagrange endpoint

Calleja, García-Azpeitia, Hénot, Lessard and Mireles James,
*From the Lagrange Triangle to the Figure Eight Choreography*, arXiv:2406.17564v3,
(3)–(8), (13)–(14), (21)–(24), and (48). -/

namespace RadiiPolynomial.Examples.Marchal

open RadiiPolynomial.Fourier
open RadiiPolynomial.WeightedLp.Bilateral RadiiPolynomial.lpOneAlg
open Complex (I)

noncomputable section

/-- The Fourier weight used in (48). -/
def sourceWeight : PosReal := ⟨11 / 10, by norm_num⟩

abbrev FourierL1 (ν : PosReal) := lpOneAlg ℤ (geomFiberZ ℂ ν)

/-- Symbol of time translation for the library's positive-exponent Fourier synthesis. -/
def phase (θ : ℝ) (k : ℤ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * I)

theorem phase_norm (θ : ℝ) (k : ℤ) : ‖phase θ k‖ = 1 := norm_exp_mul_I k θ

/-- The actual delay in (8), with the other delay equal to twice this angle. -/
def angle : ℝ := 4 * Real.pi / 3

/-- Horizontal loop of the prescribed Lagrange radius in complex coordinates. -/
def triangleRadius : ℝ := (3 : ℝ) ^ (-1 / 6 : ℝ)

def triangleLoop (k : ℤ) (t : ℝ) : ℂ := (triangleRadius : ℂ) * phase t k

end

end RadiiPolynomial.Examples.Marchal
