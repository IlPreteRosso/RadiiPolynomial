import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.ExactInterval

import Mathlib.Data.Rat.Floor

/-! Rational rounding outwards onto a fixed dyadic grid. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting

def gridScale : ℚ := 2^82

def gridInterval (I : QInterval) : QInterval :=
  ⟨(⌊I.lo*gridScale⌋:ℤ)/gridScale,(⌈I.hi*gridScale⌉:ℤ)/gridScale⟩

theorem gridInterval_contains {I : QInterval} {x : ℝ} (hx : I.Contains x) :
    (gridInterval I).Contains x := by
  have hS : 0<gridScale := by norm_num [gridScale]
  have h₁ : ((⌊I.lo*gridScale⌋:ℤ):ℚ)/gridScale ≤ I.lo :=
    (div_le_iff₀ hS).mpr (Int.floor_le _)
  have h₂ : I.hi ≤ ((⌈I.hi*gridScale⌉:ℤ):ℚ)/gridScale :=
    (le_div_iff₀ hS).mpr (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr h₁).trans hx.1,hx.2.trans (Rat.cast_le.mpr h₂)⟩

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting
