import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! Transfer the seventeen rational node estimates to the entire
parameter interval with the stated Lipschitz and validation errors. -/
namespace RadiiPolynomial.Examples.Marchal.Internal.Validation

theorem parameter_grid_point (s : ℝ) (hl : -1≤s) (hu : s≤1) :
    ∃ j : ℤ, -8≤j ∧ j≤8 ∧ |s-(j:ℝ)/8|≤1/16 := by
  let j : ℤ := ⌊8*s+1/2⌋
  have hj₁ : (j:ℝ)≤8*s+1/2 := Int.floor_le _
  have hj₂ : 8*s+1/2<(j:ℝ)+1 := Int.lt_floor_add_one _
  have hg₁ : -8≤j := by
    by_contra! h
    have hh : j≤-9 := by omega
    have hh' : (j:ℝ)≤-9 := by exact_mod_cast hh
    linarith
  have hg₂ : j≤8 := by
    by_contra! h
    have hh : 9≤j := by omega
    have hh' : (9:ℝ)≤j := by exact_mod_cast hh
    linarith
  refine ⟨j,hg₁,hg₂,abs_le.mpr ?_⟩
  constructor <;> linarith

theorem distance_lower_from_parameter_nodes
    (f : ℝ→ℝ)
    (hGrid : ∀ j : ℤ, -8≤j → j≤8 → 269/1000≤f ((j:ℝ)/8))
    (hLip : ∀ s r : ℝ, -1≤s → s≤1 → -1≤r → r≤1 →
      |f s-f r|≤(34/25:ℝ)*|s-r|)
    (s x : ℝ) (hl : -1≤s) (hu : s≤1)
    (hObs : f s-(1/10^6:ℝ)≤x) : 9/50<x := by
  obtain ⟨j,hj₁,hj₂,hj⟩ := parameter_grid_point s hl hu
  have hj₁' : -(8:ℝ)≤j := by exact_mod_cast hj₁
  have hj₂' : (j:ℝ)≤8 := by exact_mod_cast hj₂
  have h := hLip s ((j:ℝ)/8) hl hu (by linarith) (by linarith)
  have hGap : |f s-f ((j:ℝ)/8)|≤(34/25:ℝ)*(1/16) :=
    h.trans (mul_le_mul_of_nonneg_left hj (by positivity))
  have hBound := (abs_le.mp hGap).1
  linarith [hGrid j hj₁ hj₂]

end RadiiPolynomial.Examples.Marchal.Internal.Validation
