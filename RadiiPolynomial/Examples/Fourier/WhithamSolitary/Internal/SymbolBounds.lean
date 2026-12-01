import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.EntryBound
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadGrids
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.GravityFinite
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.CapillaryFinite

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

open LeanCert.Core RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Localization
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

noncomputable def caseModel : WaveCase → GraphModel
  | .gravityCase => gravityModel
  | .capillaryCase => capillaryModel

/-- Outward integer rounding on the common positive symbol grid. -/
structure GridBox where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, Repr

def GridBox.encloses (I : GridBox) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (symbolGrid : ℝ)*x ∧ (symbolGrid : ℝ)*x ≤ (I.hi : ℝ)

def GridBox.ofDyadic (I : IntervalDyadic) : GridBox where
  lo := ⌊(symbolGrid : ℚ)*I.lo.toRat⌋
  hi := ⌈(symbolGrid : ℚ)*I.hi.toRat⌉

theorem GridBox.encloses_ofDyadic {x : ℝ} {I : IntervalDyadic} (hx : x ∈ I) :
    (ofDyadic I).encloses x := by
  have hG : (0:ℝ) ≤ (symbolGrid:ℝ) := by norm_num [symbolGrid]
  constructor
  · have h := Int.floor_le ((symbolGrid : ℚ)*I.lo.toRat)
    have h' : (((ofDyadic I).lo:ℤ):ℝ) ≤ (symbolGrid:ℝ)*(I.lo.toRat:ℝ) := by
      change (↑⌊(symbolGrid : ℚ)*I.lo.toRat⌋ : ℝ) ≤ _
      exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_left hx.1 hG)
  · have h := Int.le_ceil ((symbolGrid : ℚ)*I.hi.toRat)
    have h' : (symbolGrid:ℝ)*(I.hi.toRat:ℝ) ≤ (((ofDyadic I).hi:ℤ):ℝ) := by
      change _ ≤ (↑⌈(symbolGrid : ℚ)*I.hi.toRat⌉ : ℝ)
      exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left hx.2 hG).trans h'

private theorem alpha_gravity :
    alpha (caseModel .gravityCase) (WaveCase.data .gravityCase) = ((4/(50:ℚ)^2:ℚ):ℝ) := by
  change 4/Real.pi^2*(Real.pi/(50:ℝ))^2 = _
  push_cast
  field_simp [Real.pi_ne_zero]

private def alphaBox : WaveCase → IntervalDyadic
  | .gravityCase => point (4/(50:ℚ)^2)
  | .capillaryCase =>
    let I := freqBox 100 1
    mulBox (point 3) (mulBox I I)

def symbolAlpha (w : WaveCase) : GridBox := GridBox.ofDyadic (alphaBox w)

theorem symbolAlpha_sound (w : WaveCase) :
    (symbolAlpha w).encloses (alpha (caseModel w) w.data) := by
  apply GridBox.encloses_ofDyadic
  cases w
  · rw [alpha_gravity]
    exact mem_point _
  · change 3*(Real.pi/(100:ℝ))^2 ∈ alphaBox .capillaryCase
    have h : Real.pi/(100:ℝ) ∈ freqBox 100 1 := by
      simpa [cellFrequency] using mem_freqBox 100 1
    have h3 : (3:ℝ) ∈ point 3 := by exact_mod_cast mem_point 3
    rw [pow_two]
    exact mem_mulBox h3 (mem_mulBox h h)

private theorem cellLift_eq_liftMode (w : WaveCase) (i : ℕ) :
    cellLiftSymbol (caseModel w) w.data.halfWidth i = liftMode w.data i := by
  rw [lift_row]
  cases w
  · rw [alpha_gravity]
    change _ = liftMode gravity i
    have hT : gravity.surfaceTension = 0 := rfl
    simp only [liftMode, hT, ↓reduceIte]
    change _ = 1+4*((i:ℝ)/50)^2
    push_cast
    ring
  · change 1 + (3*(Real.pi/(100:ℝ))^2)*(i:ℝ)^2 = liftMode capillary i
    rw [liftMode, ite_eq_right (by decide : capillary.surfaceTension ≠ 0)]
    change _ = 1+(↑(3:ℚ):ℝ)*((i:ℝ)*Real.pi/(100:ℝ))^2
    push_cast
    ring

private theorem case_surfaceTension (w : WaveCase) :
    (caseModel w).surfaceTension = (w.data.surfaceTension : ℝ) := by
  cases w
  · change (0:ℝ) = (↑(0:ℚ):ℝ)
    norm_num
  · change (3:ℝ) = (↑(3:ℚ):ℝ)
    norm_num

private theorem case_speed (w : WaveCase) :
    (caseModel w).speed = (w.data.speed : ℝ) := by
  cases w
  · change (11/10:ℝ) = (↑(11/10:ℚ):ℝ)
    norm_num
  · change (4/5:ℝ) = (↑(4/5:ℚ):ℝ)
    norm_num

private theorem case_symbolDomains (w : WaveCase) : SymbolDomains w.data := by
  cases w
  · exact gravity_symbolDomains
  · exact capillary_symbolDomains

private def headBox (p : WaveData) (i : ℕ) : IntervalDyadic :=
  mulBox ((dispersionBox p.surfaceTension p.halfWidth i).sub (point p.speed)) (liftModeBox p i)

private theorem mem_headBox (w : WaveCase) (i : Fin (w.data.order+1)) :
    cellLinearSymbol (caseModel w) w.data.halfWidth i.val ∈ headBox w.data i.val := by
  rw [cellLinearSymbol, cellLift_eq_liftMode, case_surfaceTension, case_speed]
  have hp : 0 < w.data.halfWidth := by cases w <;> decide
  exact mem_mulBox (IntervalDyadic.mem_sub
    (mem_dispersionBox _ hp (fun hi => (case_symbolDomains w i hi).1)
      (fun hi => (case_symbolDomains w i hi).2)) (mem_point _))
    (mem_liftModeBox _ _)

/-- Compute the finite symbol table once, shared across all matrix rows. -/
def symbolHead (w : WaveCase) : Array GridBox :=
  Array.ofFn (fun i : Fin (w.data.order+1) => GridBox.ofDyadic (headBox w.data i.val))

theorem symbolHead_sound (w : WaveCase) (i : Fin (w.data.order+1)) :
    ((symbolHead w)[i.val]!).encloses (cellLinearSymbol (caseModel w) w.data.halfWidth i.val) := by
  have h := GridBox.encloses_ofDyadic (mem_headBox w i)
  simpa [symbolHead,i.isLt] using h

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
