import RadiiPolynomial.Examples.Fourier.Duffing.Numbers

/-!
# Book §10.1 Helmholtz–Duffing on the combined carrier: the rational leaf

The third carrier of the same Duffing problem: the combined amplitude weight
`m_n = (6/5)^{|n|} (1 + |n|)²` (mass `ω_n = m_n²`) on `ℓ²(ℤ; ℂ)`, with no renormalization. The
leaf `combLeaf` of the rational-leaf adapter `Certification/Fourier/Quadratic.lean` is the Duffing
leaf `leaf` of `Examples/Fourier/Duffing/Numbers.lean` (candidate, head matrix, symbol and forcing
mirrors, index chunks and the tail constants `t2Q`, `tailInvSqQ`) with the weight `wQ`, the
constants of record and the bounds of the `Y₀` and `U_row²` parts replaced. Nothing here reads
the geometric certified zero.

The constants of record are `Y₀ = 117/500000`, `Z₀ = 1/400`, `Z₁ = 1237/10000`, `Z₂ = 42`, the
row and column bounds `R_z = 13/10000`, `C_z = 9/2000`, `R_h = 47/10000`, `C_h = 51/10000` and
the radius `3/10000`. The leaf obligations `checks` are one `decide +kernel`, the per-chunk
obligations `chunk_checks` one `native_decide`, the radii inequality one `decide +kernel`.
-/

namespace FourierDuffing.Combined.Numbers

open FourierDuffing.Numbers RadiiPolynomial.Certification.Fourier.Quadratic
open RadiiPolynomial.Certification.Fourier

/-- Combined amplitude weight `(6/5)^{|n|} (1 + |n|)²`; the `ℓ²` mass is its square. -/
def wQ (n : ℤ) : ℚ := (6 / 5 : ℚ) ^ n.natAbs * (1 + (n.natAbs : ℚ)) ^ 2

/-- The `Y₀` constant of record. -/
def Y0Q : ℚ := 117 / 500000
/-- The `Z₀` constant of record. -/
def Z0Q : ℚ := 1 / 400
/-- The `Z₁` constant of record. -/
def Z1Q : ℚ := 1237 / 10000
/-- The `Z₂` constant of record. -/
def Z2Q : ℚ := 42
/-- The radius of the certified ball. -/
def radiusQ : ℚ := 3 / 10000

/-- The upper bound of the normalized `Z₀` row sums. -/
def RzQ : ℚ := 13 / 10000
/-- The upper bound of the normalized `Z₀` column sums. -/
def CzQ : ℚ := 9 / 2000
/-- The upper bound of the composed-kernel row sums. -/
def RhQ : ℚ := 47 / 10000
/-- The upper bound of the composed-kernel column sums. -/
def ChQ : ℚ := 51 / 10000

/-- The bounds of the three `Y₀` parts: the exact part values `qsum (y0Chunk k) combLeaf.y0Term`
rounded UPWARD at 15 significant digits. -/
def YpartQ : ℕ → ℚ
  | 0 => 270545957150750 / 10 ^ 22
  | 1 => 457796544146849 / 10 ^ 24
  | _ => 270545957150750 / 10 ^ 22

/-- The bounds of the three `U_row²` parts: the exact part values
`qsum (rowChunk k) fun i => combLeaf.urowRowQ i ^ 2` rounded UPWARD at 15 significant digits. -/
def UpartQ : ℕ → ℚ
  | 0 => 229277422960119 / 10 ^ 14
  | 1 => 433709043367220 / 10 ^ 12
  | _ => 229277422960119 / 10 ^ 14

/-- **The rational leaf** of the combined carrier: the Duffing leaf `leaf` with the weight `wQ`,
the constants of record and the bounds of the `Y₀` and `U_row²` parts. -/
abbrev combLeaf : QuadFourierLeafQ :=
  { leaf with
    wQ := wQ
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

/-- **The leaf obligations** of `combLeaf`: the band and the reality of the centre, the chunk
coverage, the four combinations of record and the nonnegativity of the constants. -/
theorem checks : combLeaf.Checks := by decide +kernel

/-- **The per-chunk obligations** of `combLeaf`: the `Y₀` and `U_row²` parts and the normalized
rows and columns of every chunk. -/
theorem chunk_checks : combLeaf.ChunkChecks := by native_decide

/-- The radii inequality at `radiusQ`. -/
theorem check_radii : Z2Q * radiusQ ^ 2 - (1 - Z0Q - Z1Q) * radiusQ + Y0Q < 0 := by
  decide +kernel

end FourierDuffing.Combined.Numbers
