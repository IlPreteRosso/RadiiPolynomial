import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances

import Mathlib.Tactic

/-! The two signed Fourier levels, physical frequency and Floquet exponent. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open RadiiPolynomial
noncomputable section
inductive Slot where
  | frequency | rate
  | mode (level : Fin 2) (component : Fin 3) (k : ℤ)
  deriving DecidableEq

def geom (k : ℤ) : ℝ := (103/100 : ℝ)^k.natAbs
def w : Slot → ℝ | .mode _ _ k => geom k | _ => 1
def degree : Slot → ℝ | .mode _ _ k => max 1 |(k:ℝ)| | _ => 1
def weak (p : Slot) := w p / degree p
theorem w_pos (p : Slot) : 0<w p := by cases p <;> simp [w,geom]
theorem one_le_degree (p : Slot) : 1 ≤ degree p := by cases p <;> simp [degree]
instance : PosWeight w := ⟨w_pos⟩
instance : PosWeight weak := ⟨fun p => div_pos (w_pos p) (zero_lt_one.trans_le (one_le_degree p))⟩
abbrev State := lpOneAlg Slot (WeightedScalar ℂ w)
abbrev Rows := lpOneAlg Slot (WeightedScalar ℂ weak)

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
