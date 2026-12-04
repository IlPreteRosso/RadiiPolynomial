import RadiiPolynomial.Examples.Fourier.Duffing.Numbers

/-!
# Book §10.1 Helmholtz–Duffing on the polynomial carrier: the rational leaf

The second carrier of the same Duffing problem: the physical amplitude weight
`m_n = (1 + |n|)²` (mass `ω_n = (1 + |n|)⁴`) on `ℓ²(ℤ; ℂ)`, with no renormalization. The leaf
`polyLeaf` of the rational-leaf adapter `Certification/Fourier/Quadratic.lean` is the Duffing leaf
`leaf` of `Examples/Fourier/Duffing/Numbers.lean` (candidate, head matrix, symbol and forcing
mirrors, index chunks and the tail constants `t2Q`, `tailInvSqQ`) with the weight `weightQ`, the
constants of record and the bounds of the `Y₀` and `U_row²` parts replaced.

The constants of record are `Y₀ = 71/10⁶`, `Z₀ = 1/1000`, `Z₁ = 9/100`, `Z₂ = 36`, the row and
column bounds `R_z = 1/2000`, `C_z = 3/2000`, `R_h = C_h = 7/1000`, the symbol-norm bound
`‖2ā‖ ≤ 103/10` and the radius `1/10000`. The leaf obligations `checks` are one `decide +kernel`,
the per-chunk obligations `chunk_checks` one `native_decide`; the symbol-norm bound and the radii
inequality are one `decide +kernel` each.
-/

namespace FourierDuffing.Polynomial.Numbers

open FourierDuffing.Numbers RadiiPolynomial.Certification.Fourier.Quadratic
open RadiiPolynomial.Certification.Fourier

/-- Polynomial amplitude weight `(1 + |n|)²`; the `ℓ²` mass is its square. -/
def weightQ (n : ℤ) : ℚ := (1 + (n.natAbs : ℚ)) ^ 2

/-- The `Y₀` constant of record. -/
def Y0Q : ℚ := 71 / 10 ^ 6
/-- The `Z₀` constant of record. -/
def Z0Q : ℚ := 1 / 1000
/-- The bound of record of the symbol norm `‖2ā‖` (`check_beta`). -/
def betaQ : ℚ := 103 / 10
/-- The `Z₁` constant of record. -/
def Z1Q : ℚ := 9 / 100
/-- The `Z₂` constant of record. -/
def Z2Q : ℚ := 36
/-- The radius of the certified ball. -/
def radiusQ : ℚ := 1 / 10000
/-- A second radius at which the radii inequality holds (`check_uniqueness_radii`): the radius
of the uniqueness ball. -/
def uniquenessRadiusQ : ℚ := 1 / 100

/-- The upper bound of the normalized `Z₀` row sums. -/
def RzQ : ℚ := 1 / 2000
/-- The upper bound of the normalized `Z₀` column sums. -/
def CzQ : ℚ := 3 / 2000
/-- The upper bound of the composed-kernel row sums. -/
def RhQ : ℚ := 7 / 1000
/-- The upper bound of the composed-kernel column sums. -/
def ChQ : ℚ := 7 / 1000

/-- The bounds of the three `Y₀` parts: the exact part values `qsum (y0Chunk k) polyLeaf.y0Term`
rounded UPWARD at 15 significant digits. -/
def YpartQ : ℕ → ℚ
  | 0 => 239323065081435 / 10 ^ 23
  | 1 => 169358187966449 / 10 ^ 24
  | _ => 239323065081435 / 10 ^ 23

/-- The bounds of the three `U_row²` parts: the exact part values
`qsum (rowChunk k) fun i => polyLeaf.urowRowQ i ^ 2` rounded UPWARD at 15 significant digits. -/
def UpartQ : ℕ → ℚ
  | 0 => 884355012151162 / 10 ^ 15
  | 1 => 318610879472918 / 10 ^ 12
  | _ => 884355012151162 / 10 ^ 15

/-- **The rational leaf** of the polynomial carrier: the Duffing leaf `leaf` with the weight
`weightQ`, the constants of record and the bounds of the `Y₀` and `U_row²` parts. -/
abbrev polyLeaf : QuadFourierLeafQ :=
  { leaf with
    wQ := weightQ
    Y0c := Y0Q
    Z0c := Z0Q
    Z1c := Z1Q
    Z2c := Z2Q
    RzC := RzQ
    CzC := CzQ
    RmC := RhQ
    CmC := ChQ
    y0Parts := [(y0Chunk 0, YpartQ 0), (y0Chunk 1, YpartQ 1), (y0Chunk 2, YpartQ 2)]
    uParts := [(rowChunk 0, UpartQ 0), (rowChunk 1, UpartQ 1), (rowChunk 2, UpartQ 2)] }

/-- **The leaf obligations** of `polyLeaf`: the band and the reality of the centre, the chunk
coverage, the four combinations of record and the nonnegativity of the constants. -/
theorem checks : polyLeaf.Checks := by decide +kernel

/-- **The per-chunk obligations** of `polyLeaf`: the `Y₀` and `U_row²` parts and the normalized
rows and columns of every chunk. -/
theorem chunk_checks : polyLeaf.ChunkChecks := by native_decide

/-- The computed symbol-norm majorant is at most the bound of record `betaQ`. -/
theorem check_beta : polyLeaf.betaQ ≤ betaQ := by decide +kernel

/-- The radii inequality at `radiusQ`. -/
theorem check_radii : Z2Q * radiusQ ^ 2 - (1 - Z0Q - Z1Q) * radiusQ + Y0Q < 0 := by
  decide +kernel

/-- The radii inequality at `uniquenessRadiusQ`. -/
theorem check_uniqueness_radii :
    Z2Q * uniquenessRadiusQ ^ 2 - (1 - Z0Q - Z1Q) * uniquenessRadiusQ + Y0Q < 0 := by
  decide +kernel

end FourierDuffing.Polynomial.Numbers
