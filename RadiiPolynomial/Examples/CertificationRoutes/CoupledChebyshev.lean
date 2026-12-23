import RadiiPolynomial.Certification.IVP.Chebyshev.Proposal
import RadiiPolynomial.Certification.IVP.Chebyshev.Kernel.Face
import RadiiPolynomial.Applications.IVP.Chebyshev.AnalyticPolynomial
import RadiiPolynomial.Analysis.SequenceSpace.Chebyshev.EvaluationBounds

/-!
# A coupled nonlinear Chebyshev IVP from proposed columns

The field is
`u' = 1/256 + (u v - 1/8)/64`,
`v' = -1/512 + (u² - v² - 3/16)/64`,
with `(u,v)(-1) = (1/2, 1/4)`.
The centre is the first-order curve from the initial value, in the convention
`a₀ + 2∑ aₙ Tₙ`. The comparison and inverse columns are rounded separately.
The certificate checks the resulting finite defect and actual derivative leakage.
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

/-- Leakage bounds per pair of components: `13/50` on the diagonal, `3/250` off it. -/
def E (l j : Fin 2) : ℚ := if l = j then 13/50 else 3/250

def cert : ChebCertQ 2 where
  Y₀ := 1/1000
  Z₀ := 1/10000
  Z₁ := 161/500
  Z₂ := 3/4
  r₀ := 1/100
  R := fun _ => 3/5
  K := 3/40
  ε := 34/125
  C := 3
  B := 1/4

private theorem finiteDefect : numerics.ChecksZ₀ExactCols (10^12) cert.Z₀ := by decide +kernel

private theorem colChecksFin : ∀ l j (m : Fin 7),
    colNormS 2 numerics.A_col comparison centre 2 field l j m ≤ E l j * 2^(m : ℕ) := by
  intro l j m
  fin_cases l <;> fin_cases j <;> fin_cases m <;> decide +kernel

private theorem colChecks : ∀ l j, ∀ m < Mfar 2 field centre + 1,
    colNormS 2 numerics.A_col comparison centre 2 field l j m ≤ E l j * 2^m := by
  intro l j m hm
  have hcut : Mfar 2 field centre + 1 = 7 := by decide +kernel
  exact colChecksFin l j ⟨m, hcut ▸ hm⟩

/-- The stored record `cert` passes the kernel checks of `ChebCertQ.ChecksK`. -/
theorem solutionChecks : cert.ChecksK .exactCols (10^12) E numerics field initial := by
  refine ⟨finiteDefect, ?_, ?_, ?_, colChecks,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

noncomputable section

def ν : PosReal := ⟨2, by norm_num⟩

local instance : Fact (1 ≤ (ν : ℝ)) := ⟨by change (1 : ℝ) ≤ 2; norm_num⟩

def data : ChebyshevData ν 2 2 := ofHeadData numerics ν (by change (2 : ℝ) = ((2 : ℚ) : ℝ); norm_num)

def anchor (l : Fin 2) : ℝ := (initial l : ℝ)

private theorem certified :
    (∃! a ∈ closedBall data.abar (cert.r₀ : ℝ), data.G (banachField field) anchor a = 0) ∧
      finiteBlockMatrixNorm ν data.defect.finBlock < 1 :=
  data.certifyK field initial cert E .exactCols (10^12) solutionChecks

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
  apply data.physical_of_certified field anchor certified 1
    (fun t ht => l1Chebyshev.norm_evalAtCLM_le_of_two_le (by change (2 : ℝ) ≤ 2; exact le_rfl) t ht)
  have hc := data.norm_abar_le_of_checksCentre cert solutionChecks.centre
  have hcap : cert.centreCap = 3/5 := by decide +kernel
  rw [hcap] at hc
  calc
    (1 : ℝ) * (‖data.abar‖ + (cert.r₀ : ℝ)) ≤ 1 * ((↑(3/5 : ℚ) : ℝ) + (cert.r₀ : ℝ)) :=
      by gcongr
    _ = 61/100 := by norm_num [cert]

end

end CoupledChebyshev
