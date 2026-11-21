import RadiiPolynomial.Examples.Fourier.Duffing.Polynomial.Numbers

/-!
# Book §10.1 Helmholtz–Duffing as a first-order system: the rational checks

The first-order system `u' = λ w`, `λ w' = −λ w/10 − 4u + u² + cos t` of the Duffing problem of
`Examples/Fourier/Duffing/Polynomial/` reuses the stored data of the one-unknown leaf `polyLeaf`
(candidate, head matrix `M`, weight `(1 + |n|)²`, head `|n| ≤ 10`). No new table is stored: the
head matrix of the system is built by formula from `M` (`System/Certificate.lean`), and this file
holds the scaling, the new constants of record and their checks.

* **The scaling** `λ = 11 = N + 1` gives `Y₀`, `Z₀` and `Z₁` the same certified upper bounds as
  in the scalar polynomial example, at the same radius `1/10000`.
* **The two Schur sums** of the blocks `M(D + c₁)` and `M` of the head matrix, `D = diag(i n)`:
  the normalized row and column sums `∑ (|Re| + |Im|)(T_ij) w_i / w_j` over the head, with the
  entries `M_ij (c₁ + i j)` (`b00Q`) and `M_ij`, at most `R00Q`, `C00Q`, `R01Q`, `C01Q`, and the
  block norms of record `A00Q = 16.34`, `A01Q = 10.96` with `R C ≤ A²`.
* **The `Y₀` sum of the `w` row**: the coefficients of the `w` row of the residual are
  `(i n/λ)` times those of the one-unknown residual, so its squared norm is
  `∑_{|n| ≤ 20} (n²/λ²) y0Term n` (`y0wTerm`), at most `Y0Q²` of the one-unknown record.
* **The constants of record of the system**: `‖A_X‖ ≤ AXsQ = 27.3` (the larger row sum of block
  norms, `A00Q + A01Q` for `u` and `((10 A00Q + 1) + 10 A01Q)/λ` for `w`, `‖D‖ ≤ N = 10` on the
  head), `2 K ‖A_X‖ ≤ 2 K AXsQ = Z2sQ = 546` (`K = 10`), and the radii inequality at the stored radius
  `1/10000` with `Y₀ = Y0Q`, `Z₀ = Z0Q`, `Z₁ = Z1Q` of the one-unknown record.

The Schur sums and the `Y₀` sum are one `native_decide` (`chunk_checks`: 21-term sums of 21-term
products of eight-digit rationals); the combinations of record and the radii inequality are one
`decide +kernel` each.
-/

namespace FourierDuffing.System.Numbers

open FourierDuffing.Numbers FourierDuffing.Polynomial.Numbers
open RadiiPolynomial.Certification.Fourier RadiiPolynomial.Certification.Fourier.Quadratic

/-- **The scaling** `u' = λ w` of the derivative unknown (example data: `λ = N + 1 = 11`). -/
abbrev lam : ℕ := 11

/-- The entries `M_ij (c₁ + i j)` of the block `M(D + c₁)` of the head matrix. -/
def b00Q (i j : ℤ) : ℚ × ℚ := cmul (polyLeaf.MQ i j) (c₁Q, (j : ℚ))

/-- The normalized row sum `∑_{|j| ≤ 10} (|Re| + |Im|)(b_ij) w_i / w_j` of a head block. -/
def schurRowQ (b : ℤ → ℤ → ℚ × ℚ) (i : ℤ) : ℚ :=
  qsum (idx 10) fun j => reim (b i j) * weightQ i / weightQ j

/-- The normalized column sum `∑_{|i| ≤ 10} (|Re| + |Im|)(b_ij) w_i / w_j` of a head block. -/
def schurColQ (b : ℤ → ℤ → ℚ × ℚ) (j : ℤ) : ℚ :=
  qsum (idx 10) fun i => reim (b i j) * weightQ i / weightQ j

/-- The `Y₀` summand of the `w` row: `(n²/λ²) ‖coeff (G ā) n‖² w_n²` (EXACT). -/
def y0wTerm (n : ℤ) : ℚ := (n : ℚ) ^ 2 / (lam : ℚ) ^ 2 * polyLeaf.y0Term n

/-- The bound of the row sums of `M(D + c₁)`. -/
def R00Q : ℚ := 1627 / 100
/-- The bound of the column sums of `M(D + c₁)`. -/
def C00Q : ℚ := 82 / 5
/-- The block norm of record of `M(D + c₁)`. -/
def A00Q : ℚ := 817 / 50
/-- The bound of the row sums of `M`. -/
def R01Q : ℚ := 1247 / 100
/-- The bound of the column sums of `M`. -/
def C01Q : ℚ := 963 / 100
/-- The block norm of record of `M`. -/
def A01Q : ℚ := 274 / 25
/-- The bound of record of `‖A_X‖`. -/
def AXsQ : ℚ := 273 / 10
/-- The `Z₂` constant of record of the system. -/
def Z2sQ : ℚ := 546

/-- **The per-row obligations** (ONE conjunction, `native_decide`): the Schur rows and columns of
the blocks `M(D + c₁)` and `M`, and the `Y₀` sum of the `w` row. -/
abbrev ChunkChecks : Prop :=
  (∀ i ∈ idx 10, schurRowQ b00Q i ≤ R00Q) ∧ (∀ j ∈ idx 10, schurColQ b00Q j ≤ C00Q) ∧
  (∀ i ∈ idx 10, schurRowQ polyLeaf.MQ i ≤ R01Q) ∧
  (∀ j ∈ idx 10, schurColQ polyLeaf.MQ j ≤ C01Q) ∧
  qsum (idx2 10) y0wTerm ≤ Y0Q ^ 2

/-- **The per-row obligations** of the system. -/
theorem chunk_checks : ChunkChecks := by native_decide

/-- **The combinations of record** (ONE conjunction, `decide +kernel`): the Schur products, the
nonnegativity of the bounds, the two row sums of block norms against `AXsQ` (the head diagonal
`D` has norm at most `N = 10`; the tail entries of the tail inverse are at most `1`, so every
block norm of record is at least `1`), and `2 K AXsQ ≤ Z2sQ` at `K = 10`. -/
abbrev Checks : Prop :=
  R00Q * C00Q ≤ A00Q ^ 2 ∧ R01Q * C01Q ≤ A01Q ^ 2 ∧
  0 ≤ R00Q ∧ 0 ≤ C00Q ∧ 0 ≤ R01Q ∧ 0 ≤ C01Q ∧
  1 ≤ A00Q ∧ 1 ≤ A01Q ∧ 1 ≤ (10 * A00Q + 1) / lam ∧ 1 ≤ 10 * A01Q / lam ∧
  A00Q + A01Q ≤ AXsQ ∧ (10 * A00Q + 1) / lam + 10 * A01Q / lam ≤ AXsQ ∧
  2 * 10 * AXsQ ≤ Z2sQ

/-- **The combinations of record** of the system. -/
theorem checks : Checks := by decide +kernel

/-- **The radii inequality** of the system at the stored radius `1/10000`, with the `Y₀`, `Z₀`,
`Z₁` constants of record of the one-unknown leaf and `Z₂ = 546`. -/
theorem check_radii : Z2sQ * radiusQ ^ 2 - (1 - Z0Q - Z1Q) * radiusQ + Y0Q < 0 := by
  decide +kernel

end FourierDuffing.System.Numbers
