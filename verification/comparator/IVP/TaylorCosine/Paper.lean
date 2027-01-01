import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Evaluation
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.Symmetrize
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Tactic.NormNum

/-!
# Example 8.1 in one-sided cosine coefficients

The IVP is x' = x² − x, x(0) = 1/2. The conversion and enclosure below
are additional questions about this IVP. Only generic sequence operations
are imported from the library.
-/

noncomputable section
open RadiiPolynomial

namespace TaylorCosine

def one : PosReal := ⟨1, by norm_num⟩
def two : PosReal := ⟨2, by norm_num⟩

instance : Fact (1 ≤ (two : ℝ)) := ⟨by change (1 : ℝ) ≤ 2; norm_num⟩

abbrev State := Fin 1 → l1Chebyshev two

/-- The constant is read once and positive coefficients twice, against Tₖ(t). -/
def path (b : State) (t : ℝ) (i : Fin 1) : ℝ := (b i).eval t

/-- Mirror before Laurent convolution to obtain the coefficients of x² − x. -/
def field (b : State) (i : Fin 1) : l1Chebyshev two :=
  let x := l1Chebyshev.symmetrize (b i)
  x * x - x

/-- The value at zero replaces the endpoint row. For m = n+1 the remaining
rows read 2m bₘ + fₘ₊₁ − fₘ₋₁ = 0. -/
def Rows (b : State) : Prop :=
  (∀ i n, (b i).toSeq (Int.negSucc n) = 0) ∧
  (∀ i, path b 0 i = 1 / 2) ∧
  ∀ i (n : ℕ), 2 * ((n : ℝ) + 1) * (b i).toSeq (↑(n + 1 : ℕ) : ℤ) +
    (field b i).toSeq (↑(n + 2 : ℕ) : ℤ) - (field b i).toSeq (↑n : ℤ) = 0

/-- Stored coefficients, with all other entries zero. -/
def centre : l1Chebyshev two :=
  l1Chebyshev.single 0 (1/2) +
  l1Chebyshev.single 1 (-231577/1966080) +
  l1Chebyshev.single 3 (4087/1769472) +
  l1Chebyshev.single 5 (-379/6881280) +
  l1Chebyshev.single 7 (1/786432) +
  l1Chebyshev.single 9 (-31/743178240)

end TaylorCosine
end
