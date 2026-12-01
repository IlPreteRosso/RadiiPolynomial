import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualPP
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualQP
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.QQWave

noncomputable section
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative ContinuousLinearMap

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

def assemblyPQCap : WaveCase → ℝ
  | .gravityCase => 103/1000
  | .capillaryCase => 28/1000

def periodicCap : WaveCase → ℝ
  | .gravityCase => 127/1000
  | .capillaryCase => 118/1000

/-- The head-output estimate for tail input, the remaining finite block. -/
def PQBound : Prop :=
  ∀ (w : WaveCase) (x : SeriesL2), SeriesEven x → SeriesReal x →
    ‖lowCut w.data.order (waveDefect w (highCut w.data.order x))‖ ≤
      assemblyPQCap w * ‖highCut w.data.order x‖

private theorem cap_nonneg (w : WaveCase) : 0 ≤ periodicCap w := by
  cases w <;> norm_num [periodicCap]

private theorem cap_budget (w : WaveCase) :
    ppCap w^2+(assemblyPQCap w)^2+(qpCap w:ℝ)^2+(qqCap w:ℝ)^2 ≤ (periodicCap w)^2 := by
  cases w <;> norm_num [ppCap,assemblyPQCap,qpCap,qqCap,periodicCap]

private theorem cut_sum (N : ℕ) (x : SeriesL2) :
    lowCut N x+highCut N x=x := by
  change x-highCut N x+highCut N x=x
  exact sub_add_cancel _ _

private theorem square_two_inputs (F : SeriesL2 →L[ℂ] SeriesL2) (a b : ℝ) (p q : SeriesL2)
    (hp : ‖F p‖ ≤ a*‖p‖) (hq : ‖F q‖ ≤ b*‖q‖) :
    ‖F (p+q)‖^2 ≤ (a^2+b^2)*(‖p‖^2+‖q‖^2) := by
  have h : ‖F (p+q)‖ ≤ a*‖p‖+b*‖q‖ := by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add hp hq)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith only [sq_nonneg (a*‖q‖-b*‖p‖)])

theorem wave_defect_norm_of_pq (hpq : PQBound)
    (w : WaveCase) (x : SeriesL2) (he : SeriesEven x) (hr : SeriesReal x) :
    ‖waveDefect w x‖ ≤ periodicCap w*‖x‖ := by
  let N := w.data.order
  let E := waveDefect w
  let p := lowCut N x
  let q := highCut N x
  have hP := square_two_inputs ((lowCut N).comp E) (ppCap w) (assemblyPQCap w) p q
    (wave_pp_bound w x he hr) (hpq w x he hr)
  have hQ := square_two_inputs ((highCut N).comp E) (qpCap w:ℝ) (qqCap w:ℝ) p q
    (wave_qp_bound w x he hr) (checked_QQ w q (highCut_high N x))
  have hs : p+q=x := cut_sum N x
  rw [hs] at hP hQ
  have hx : ‖x‖^2=‖p‖^2+‖q‖^2 := cut_sq N x
  have hy : ‖E x‖^2=‖lowCut N (E x)‖^2+‖highCut N (E x)‖^2 := cut_sq N (E x)
  change ‖E x‖ ≤ periodicCap w*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (cap_nonneg w) (norm_nonneg _))).1
  rw [mul_pow,hy]
  calc
    _ ≤ (ppCap w^2+assemblyPQCap w^2)*(‖p‖^2+‖q‖^2) +
        ((qpCap w:ℝ)^2+(qqCap w:ℝ)^2)*(‖p‖^2+‖q‖^2) := add_le_add hP hQ
    _ = (ppCap w^2+assemblyPQCap w^2+(qpCap w:ℝ)^2+(qqCap w:ℝ)^2)*‖x‖^2 := by rw [hx]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cap_budget w) (sq_nonneg _)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
