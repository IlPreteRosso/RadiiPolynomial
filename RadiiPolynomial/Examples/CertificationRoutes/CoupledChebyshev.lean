import RadiiPolynomial.Certification.IVP.Chebyshev.Proposal
import RadiiPolynomial.Certification.IVP.Chebyshev.Generated
import RadiiPolynomial.Certification.IVP.Chebyshev.Physical

/-!
# A coupled nonlinear Chebyshev IVP from proposed columns

The field is
`u' = 1/256 + (u v - 1/8)/64`,
`v' = -1/512 + (u² - v² - 3/16)/64`,
with `(u,v)(-1) = (1/2, 1/4)`.
The centre is the first-order curve from the initial value, in the convention
`a₀ + 2∑ aₙ Tₙ`. The comparison and inverse columns are rounded separately.
The bounds and the radius are computed from these data. The kernel checks that the computed
certificate is accepted and that its trajectory stays in the ball of radius `61/100`.
-/

open scoped NNReal
open RadiiPolynomial Certification.Rational ChebyshevIVP MvPolyBridge Metric Set

namespace CoupledChebyshev

def centre (l : Fin 2) : Array ℚ :=
  if l = 0 then #[1/2 + 1/256, 1/512, 0] else #[1/4 - 1/512, -1/1024, 0]

def initial (l : Fin 2) : ℚ := if l = 0 then 1/2 else 1/4

def field (l : Fin 2) : CompPoly 2 :=
  let x : CompPoly 2 := .X 0
  let y : CompPoly 2 := .X 1
  if l = 0 then .C (1/256) + .smul (1/64) (x*y - .C (1/8))
  else .C (-1/512) + .smul (1/64) (x*x - y*y - .C (3/16))

private def nearest (s : ℚ) (x : ℚ) : ℚ := ((s*x + 1/2).floor : ℚ) / s

def comparison (l j : Fin 2) (m : ℕ) : Array ℚ :=
  (comparisonColumns 2 field centre l j m).map (nearest (2^10))

/-- Stored proposal from the six-dimensional solve, with denominator `2^20`. -/
private def packed : Array (Array ℚ) := #[
  #[-263195/262144, -265/131072, -9/524288, -16337/1048576, -8161/1048576, 1/131072],
  #[525851/524288, 526381/1048576, 265/524288, 1533/131072, 2043/262144, 255/131072],
  #[-527441/1048576, -795/524288, 131065/524288, -12253/1048576, -6121/1048576, 3/524288],
  #[-8169/1048576, -255/65536, 1/262144, -1040527/1048576, 4001/1048576, -3/131072],
  #[1533/262144, 2043/524288, 255/262144, 130313/131072, 130063/262144, -125/131072],
  #[-3063/524288, -765/262144, 3/1048576, -518251/1048576, 375/131072, 131063/524288]]

/-- On the rounded comparison columns, the builder with storage rounding `nearest (2^20)`
returns the stored `packed` array used by the certificate. -/
theorem proposed_eq : proposeInverse 2 comparison (nearest (2^20)) = some packed := by
  decide +kernel

def numerics : IVP.HeadData 2 2 where
  A_col := columnsOfArray 2 packed
  DF_col := comparison
  abar_Q := centre
  ν_q := 2
  habar_size := by decide +kernel

/-- Both cross-component entries are active and changed by rounding. -/
theorem cross_entries :
    compPolyDFQ field centre 0 1 1 0 = -129/16384 ∧
    compPolyDFQ field centre 1 0 1 0 = -129/8192 ∧
    (comparison 0 1 0).getD 1 0 = -1/128 ∧
    (comparison 1 0 0).getD 1 0 = -1/64 := by decide +kernel

/-- There is actual leakage in the head, above the cutoff and beyond the far threshold. -/
theorem positive_leakage :
    0 < colNormS 2 numerics.A_col comparison centre 2 field 0 1 0 ∧
    0 < colNormS 2 numerics.A_col comparison centre 2 field 0 1 3 ∧
    0 < colNormS 2 numerics.A_col comparison centre 2 field 0 1 7 := by decide +kernel

/-- The overly tight off-diagonal budget is rejected by a high column. -/
theorem narrow_offdiag_rejected :
    (1/250 : ℚ) * 2^3 < colNormS 2 numerics.A_col comparison centre 2 field 1 0 3 := by
  decide +kernel

/-- The certificate of the stored head. The finite defect, the leakage of the rounded comparison and
the radius are computed. -/
def cert : ChebCertQ 2 :=
  .ofHead numerics field initial (defectCap (defectGrid 2 numerics.ν_q) numerics)

/-- The computed certificate is accepted, and the computed bound of its trajectory is at most
`61/100`. -/
theorem accepted : cert.Accepts ∧ trajectoryCapQ 2 centre 2 cert.r₀ ≤ 61/100 := by decide +kernel

noncomputable section

def ν : PosReal := ⟨2, by norm_num⟩

local instance : Fact (1 ≤ (ν : ℝ)) := ⟨by change (1 : ℝ) ≤ 2; norm_num⟩

def data : ChebyshevData ν 2 2 := ofHeadData numerics ν (by change (2 : ℝ) = ((2 : ℚ) : ℝ); norm_num)

def anchor (l : Fin 2) : ℝ := (initial l : ℝ)

private theorem certified :
    (∃! a ∈ closedBall data.abar (cert.r₀ : ℝ), data.G (banachField field) anchor a = 0) ∧
      finiteBlockMatrixNorm ν data.defect.finBlock < 1 :=
  have hν := data.toAtWeight.ν_q_pos
  data.certifyK field initial cert _ .exactCols _ (checksK_ofHead numerics field initial hν
    (checksZ₀By_defectCap (defectGrid_pos hν) numerics hν.le) accepted.1)

/-- Realize the same coefficient witness that the checked inequalities select. -/
def trajectory : ℝ → Fin 2 → ℝ :=
  x_sol (oneSidedEmbed (data.certifiedOneSidedRoot (banachField field) anchor certified).val)

/-- The anchored nonlinear system has this trajectory. It stays in the ball of radius
`61/100` and is the only one with its initial value on `[-1, 1]`. -/
theorem physical_solution :
    IsSolution (IVP.vectorField field) anchor (61/100) trajectory ∧
      ∀ g : ℝ → Fin 2 → ℝ, g (-1) = anchor → ContinuousOn g (Icc (-1 : ℝ) 1) →
        (∀ t ∈ Ico (-1 : ℝ) 1, HasDerivWithinAt g (IVP.vectorField field (g t)) (Ici t) t) →
        EqOn g trajectory (Icc (-1 : ℝ) 1) := by
  let root := data.certifiedOneSidedRoot (banachField field) anchor certified
  obtain ⟨h, -, unique, -⟩ := data.physical_of_rows field anchor root.property.1 root.property.2
  have hcap : (trajectoryCapQ 2 centre 2 cert.r₀ : ℝ) ≤ 61/100 :=
    (Rat.cast_le.2 accepted.2).trans_eq (by norm_num)
  exact ⟨{ h with in_R := fun t ht => closedBall_subset_closedBall hcap (h.in_R t ht) }, unique⟩

end

end CoupledChebyshev
