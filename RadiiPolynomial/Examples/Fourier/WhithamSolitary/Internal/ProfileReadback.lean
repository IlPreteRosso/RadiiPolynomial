import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CenterTermProfile
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LiftProfiles

noncomputable section
open MeasureTheory Set Complex
open scoped Interval

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

/-- The interior coefficients in the physical graph product rule. -/
def derivativeProfile (m : GraphModel) (p : WaveData) : CenterTerm → ℝ → ℝ
  | .zero => fun x => -2*m.lift*centerSecond p x
  | .first => fun x => -4*m.lift*centerSlope p x
  | .second => fun x => 2*interiorCenter p x

theorem actualTermProfile_readback (m : GraphModel) (p : WaveData)
    (hZ : ∀ i : ℕ, liftMode p i = 1 + m.lift * (cellFrequency p.halfWidth i)^2)
    (hF : ∀ i : ℕ, centerTermFactor .first p i = 4*m.lift*cellFrequency p.halfWidth i)
    (k : CenterTerm) (x : ℝ) :
    actualTermProfile k p x = derivativeProfile m p k x := by
  have hμ (i : ℕ) : (WaveData.cosineMultiplicity i : ℝ) = if i = 0 then 1 else 2 := by
    by_cases h : i = 0 <;> norm_num [WaveData.cosineMultiplicity,h]
  cases k
  · unfold actualTermProfile derivativeProfile centerSecond cosineTable
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [termAmplitude, hμ, centerTermFactor, hZ, cellTrig, cellCos, cellFrequency, derivTwoRows]
    split_ifs <;> ring
  · unfold actualTermProfile derivativeProfile centerSlope cosineSlope
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [termAmplitude, hμ, hF, cellTrig, cellFrequency]
    split_ifs <;> ring
  · unfold actualTermProfile derivativeProfile interiorCenter cosineTable
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [termAmplitude, hμ, centerTermFactor, cellTrig, cellCos, cellFrequency]
    ring

theorem gravity_profile_readback (k : CenterTerm) :
    actualTermProfile k gravity = derivativeProfile gravityModel gravity k := by
  funext x
  apply actualTermProfile_readback
  · exact gravity_liftMode_exact
  · intro i
    change 16*((i : ℝ)/50)/Real.pi = 4*(4/Real.pi^2)*((i : ℝ)*Real.pi/50)
    field_simp [Real.pi_ne_zero]
    ring

theorem capillary_profile_readback (k : CenterTerm) :
    actualTermProfile k capillary = derivativeProfile capillaryModel capillary k := by
  funext x
  apply actualTermProfile_readback
  · exact capillary_liftMode_exact
  · intro i
    have ht : capillary.surfaceTension ≠ 0 := by decide
    simp only [centerTermFactor, ite_eq_right ht]
    rfl

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
