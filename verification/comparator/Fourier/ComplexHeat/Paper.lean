import RadiiPolynomial.Analysis.SequenceSpace.Fourier.Realization
import RadiiPolynomial.Analysis.SequenceSpace.WeightedLp.Carrier
import RadiiPolynomial.Examples.Fourier.ComplexHeat.Numbers
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.UnitInterval

/-!
Input-only statement of the two coefficient IVPs compared in §7.1 of Takayasu,
Lessard, Jaquette and Okamoto. Local time runs from zero to one on each step.
The coefficient table comes from the authors' saved example.
-/

noncomputable section
open scoped ENNReal ComplexConjugate unitInterval
open RadiiPolynomial RadiiPolynomial.WeightedLp

namespace ComplexHeatComparator

abbrev State := WeightedLp ℤ (WeightedScalar ℂ (fun _ : ℤ => (1 : ℝ))) 1
abbrev Path := C(I, State)

def initial : State :=
  WeightedLp.single 0 (50 : ℂ) + WeightedLp.single (1 : ℤ) (-25 : ℂ) +
    WeightedLp.single (-1 : ℤ) (-25 : ℂ)

def pathExtension (u : Path) (t : ℝ) : State := u (Set.projIcc 0 1 zero_le_one t)

def stepIncrement (i : ℕ) : ℂ :=
  ((29/256000 : ℚ) : ℝ) *
    (⟨1 / 2, if i < 128 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2)⟩ : ℂ)

def rightHandSide (z : ℂ) (a : State) (k : ℤ) : ℂ :=
  z * ((-((2 * Real.pi)^2 * (k : ℝ)^2) : ℝ) * coeff a k +
    ∑' m : ℤ, coeff a (k-m) * coeff a m)

def archivedCenter : State :=
  ∑ k ∈ RadiiPolynomial.Examples.Fourier.ComplexHeat.endpointModes,
    WeightedLp.single k
      ((RadiiPolynomial.Examples.Fourier.ComplexHeat.endpointRow k).1 +
        Complex.I * (RadiiPolynomial.Examples.Fourier.ComplexHeat.endpointRow k).2)

def profile (a : State) (x : ℝ) : ℂ :=
  RadiiPolynomial.Fourier.realization (coeff a) ((2 * Real.pi) * x)

/-- A competing solution needs the prescribed initial state, exact joins and
the interior equation at each mode. Entries from index 256 onward are free. -/
def Follows (z : ℕ → ℂ) (u : ℕ → Path) : Prop :=
  u 0 0 = initial ∧ (∀ i, i + 1 < 256 → u (i + 1) 0 = u i 1) ∧
    ∀ i < 256, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
      HasDerivAt (fun s : ℝ => coeff (pathExtension (u i) s) k)
        (rightHandSide (z i) (pathExtension (u i) t) k) t

/-- Each contour determines its active segments uniquely. The two endpoint states
are separated in coefficient norm and their physical profiles differ. -/
def ContourGoal : Prop :=
  ∃ upper lower : ℕ → Path,
    Follows stepIncrement upper ∧ Follows (fun i => conj (stepIncrement i)) lower ∧
    (∀ w, Follows stepIncrement w → ∀ i < 256, w i = upper i) ∧
    (∀ w, Follows (fun i => conj (stepIncrement i)) w → ∀ i < 256, w i = lower i) ∧
    ‖upper 255 1 - archivedCenter‖ < (22 / 1000 : ℝ) ∧
    (1320987 / 1000 : ℝ) ≤ ‖upper 255 1 - lower 255 1‖ ∧
    (1668 / 10 : ℝ) < (coeff (upper 255 1) 0).im ∧
    ∃ x : ℝ, (profile (upper 255 1) x).im ≠ 0 ∧
      profile (upper 255 1) x ≠ profile (lower 255 1) x

end ComplexHeatComparator
