import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductOperator
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.Diagonal
import RadiiPolynomial.Analysis.SequenceSpace.Geometric.Primitive
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.AnchoredPrimitive
import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ProductCarrier

/-!
# The operators of the BBM family

The BBM equation `u_t + u_x + u u_x - u_xxt = 0` on the circle reads
`u_t = D (u + u²/2)` with `D = -(1 - ∂²)⁻¹ ∂`, whose Fourier symbol is
`d_k = -i k / (1 + k²)`. Integrating in time over `[0, T]` turns it into the fixed-point
problem `a = b + K (a + a * a / 2)` on the product carrier (first index: space, Fourier modes
`k : ℤ`; second index: time), with `K` the time-scaled operator acting by `D` in space and by a
primitive in time. The residual of this problem is `BBM.residual` (`Applications/BBM/Residual`).

Contents (namespace `RadiiPolynomial.BBM`):

* The symbol `symbol k = -(i k) / (1 + k²)`, `symbol_eq` (`symbol k = ((-k)/(1 + k²) : ℝ) * i`),
  `norm_symbol` (`‖symbol k‖ = |k| / (1 + k²)`) and the bound `norm_symbol_le` (`≤ 1/2`, from
  Mathlib's `two_mul_le_add_sq`).
* `symbolOp u : lpOneAlg ℤ (WeightedScalar ℂ u) →L[ℂ] lpOneAlg ℤ (WeightedScalar ℂ u)`, the
  diagonal `lpOneAlg.diagCLM` of the symbol at constant `1/2`, for every positive weight `u`, with
  `norm_symbolOp_le` (`‖D‖ ≤ 1/2`).
* The time-scaled operators on the product carrier, for every positive submultiplicative space
  weight `u` and every real time `T`:
  `chebOp u μ T = ((T/2 : ℝ) : ℂ) • (D ⊗ chebPrimitive μ)` (Chebyshev time, `1 ≤ μ`, the
  time interval `[0, T]` read as `[-1, 1]`) and
  `taylorOp u ρ T = (T : ℂ) • (D ⊗ geomPrimitive ρ)` (Taylor time, every `ρ > 0`), with the bound
  `norm_taylorOp_le` (`‖taylorOp u ρ T‖ ≤ T · (1/2) · ρ` for `0 ≤ T`). The product `⊗` is
  `lpOneAlg.tensorOp` (`WeightedL1/ProductOperator`).

Consumed by `Examples/BBM/TaylorSource` (the source certificate) and `Examples/BBM/Dilation` (the
transported zero).
-/

noncomputable section

namespace RadiiPolynomial

namespace BBM

/-! ### The symbol -/

/-- The symbol of `D = -(1 - ∂²)⁻¹ ∂`: `symbol k = -(i k) / (1 + k²)`. -/
def symbol (k : ℤ) : ℂ := -(Complex.I * k) / (1 + (k : ℂ) ^ 2)

/-- `symbol k` is `i` times the real number `-k / (1 + k²)`. -/
theorem symbol_eq (k : ℤ) :
    symbol k = (((-(k : ℝ)) / (1 + (k : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I := by
  unfold symbol
  push_cast
  ring

/-- `‖symbol k‖ = |k| / (1 + k²)`. -/
theorem norm_symbol (k : ℤ) : ‖symbol k‖ = |(k : ℝ)| / (1 + (k : ℝ) ^ 2) := by
  rw [symbol_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + (k : ℝ) ^ 2)]

/-- `‖symbol k‖ ≤ 1/2` for every `k`. -/
theorem norm_symbol_le (k : ℤ) : ‖symbol k‖ ≤ 1 / 2 := by
  rw [norm_symbol, div_le_iff₀ (by positivity)]
  nlinarith [two_mul_le_add_sq |(k : ℝ)| 1, sq_abs (k : ℝ)]

/-! ### The diagonal operator of the symbol -/

section SymbolOp

variable (u : ℤ → ℝ) [PosWeight u]

/-- The diagonal operator `(D a)_k = symbol k * a_k` on `lpOneAlg ℤ (WeightedScalar ℂ u)`, every
positive weight `u` (`lpOneAlg.diagCLM` at constant `1/2`). -/
def symbolOp : lpOneAlg ℤ (WeightedScalar ℂ u) →L[ℂ] lpOneAlg ℤ (WeightedScalar ℂ u) :=
  lpOneAlg.diagCLM symbol (1 / 2) norm_symbol_le

/-- `‖D‖ ≤ 1/2`. -/
theorem norm_symbolOp_le : ‖symbolOp u‖ ≤ 1 / 2 :=
  lpOneAlg.norm_diagCLM_le _ _ _ (by norm_num)

end SymbolOp

/-! ### The time-scaled operators on the product carrier -/

section TimeOps

variable (u : ℤ → ℝ) [SubMulWeightBase u]

/-- Chebyshev time: `chebOp u μ T = ((T/2 : ℝ) : ℂ) • (D ⊗ chebPrimitive μ)` on
`l1Product ℂ u (k ↦ μ^|k|)`, `1 ≤ μ`, every real `T`. -/
def chebOp (μ : PosReal) [Fact (1 ≤ (μ : ℝ))] (T : ℝ) :
    l1Product ℂ u (fun k : ℤ => (μ : ℝ) ^ k.natAbs)
      →L[ℂ] l1Product ℂ u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) :=
  ((T / 2 : ℝ) : ℂ) • lpOneAlg.tensorOp u (fun k : ℤ => (μ : ℝ) ^ k.natAbs) (symbolOp u)
    (lpOneAlg.chebPrimitive μ)

/-- Taylor time: `taylorOp u ρ T = (T : ℂ) • (D ⊗ geomPrimitive ρ)` on
`l1Product ℂ u (n ↦ ρ^n)`, every `ρ > 0`, every real `T`. -/
def taylorOp (ρ : PosReal) (T : ℝ) :
    l1Product ℂ u (fun n : ℕ => (ρ : ℝ) ^ n) →L[ℂ] l1Product ℂ u (fun n : ℕ => (ρ : ℝ) ^ n) :=
  ((T : ℝ) : ℂ) • lpOneAlg.tensorOp u (fun n : ℕ => (ρ : ℝ) ^ n) (symbolOp u)
    (lpOneAlg.geomPrimitive ρ)

/-- `‖taylorOp u ρ T‖ ≤ T · (1/2) · ρ` for `0 ≤ T`. -/
theorem norm_taylorOp_le (ρ : PosReal) {T : ℝ} (hT : 0 ≤ T) :
    ‖taylorOp u ρ T‖ ≤ T * (1 / 2) * ρ := by
  have h1 := norm_symbolOp_le u
  have h2 : ‖(lpOneAlg.geomPrimitive ρ : lpOneAlg ℕ (WeightedScalar ℂ (fun n : ℕ => (ρ : ℝ) ^ n))
      →L[ℂ] lpOneAlg ℕ (WeightedScalar ℂ (fun n : ℕ => (ρ : ℝ) ^ n)))‖ ≤ ρ :=
    lpOneAlg.norm_geomPrimitive_le ρ
  have h3 := lpOneAlg.norm_tensorOp_le u (fun n : ℕ => (ρ : ℝ) ^ n) (symbolOp u)
    (lpOneAlg.geomPrimitive ρ)
  rw [taylorOp, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num))) hT

end TimeOps

end BBM

end RadiiPolynomial

end
