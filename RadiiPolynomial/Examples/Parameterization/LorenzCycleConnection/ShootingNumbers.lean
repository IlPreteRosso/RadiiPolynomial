import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Numbers
import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.CompactEncoding

import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic

/-! Normalized 483-variable shooting box with binary64 node centers and decimal phase and duration centers. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
abbrev Index := Fin 483
abbrev Coordinates := Index → ℝ

def nodeEntries : Array ℤ := (RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.binary64Grid104 (include_str "data"/"nodes.b64")).getD #[]

def matrixDenom : ℤ := 2^104
def position (k : Fin 160) (i : Fin 3) : Index :=
  ⟨3*k.val+i.val, by omega⟩

def unstablePhase : Index := 480
def stablePhase : Index := 481
def duration : Index := 482

def rowWeight (i : Index) : ℚ := if i.val<480 then 1 else 1/100

def physicalCenterQ (i : Index) : ℚ :=
  if i.val<480 then (nodeEntries[i.val]!:ℚ)/matrixDenom
  else if i=unstablePhase then unstablePhaseCenter
  else if i=stablePhase then stablePhaseCenter
  else flightCenter

noncomputable def normalCenter (i : Index) : ℝ := ((physicalCenterQ i/rowWeight i:ℚ):ℝ)

noncomputable def physicalCoordinates (u : Coordinates) (i : Index) : ℝ :=
  (rowWeight i:ℝ)*u i

noncomputable def node (u : Coordinates) (j : Fin 160) : Spatial :=
  fun i => physicalCoordinates u (position j i)

theorem rowWeight_pos (i : Index) : 0 < (rowWeight i:ℝ) := by
  unfold rowWeight
  split_ifs <;> norm_num

theorem physical_center (i : Index) : physicalCoordinates normalCenter i = (physicalCenterQ i:ℝ) := by
  rw [physicalCoordinates,normalCenter,Rat.cast_div]
  field_simp [(rowWeight_pos i).ne']

def shootingRadius : ℝ := 1/100000

def flightStep (u : Coordinates) : ℝ := physicalCoordinates u duration / 160

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
