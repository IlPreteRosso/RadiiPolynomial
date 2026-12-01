import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.FourierState

import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.LinearLift

import RadiiPolynomial.Analysis.SequenceSpace.WeightedL1.ScalarInstances

import RadiiPolynomial.Core.Quadratic

import Mathlib.Tactic

/-! Frequency, Floquet exponent and the six bilateral Fourier rows. The weak
source weight absorbs one time derivative at the original geometric radius. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open RadiiPolynomial
noncomputable section
theorem geom_add (i j : ℤ) : geom (i+j) ≤ geom i * geom j := by
  unfold geom
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Int.natAbs_add_le _ _)

def select : Slot → Slot → Option (Slot × ℂ)
  | .frequency, .mode n j k => some (.mode n j k, Complex.I*(k:ℂ))
  | .rate, .mode n j k => some (.mode n j k, (n.val:ℂ))
  | .mode n i k, .mode m j l =>
    if h : n.val+m.val<2 then
      if i=0 ∧ j=2 then some (.mode ⟨_,h⟩ 1 (k+l),1)
      else if i=0 ∧ j=1 then some (.mode ⟨_,h⟩ 2 (k+l),-1)
      else none
    else none
  | _,_ => none

def atom (i j : Slot) : Rows := match select i j with
  | none => 0
  | some (p,z) => lpOneAlg.single p z

private theorem scaled {p : Slot} {z : ℂ} {C : ℝ}
    (h : ‖z‖*w p ≤ C*degree p) : ‖lpOneAlg.single (E:=WeightedScalar ℂ weak) p z‖ ≤ C := by
  rw [lpOneAlg.norm_single,WeightedScalar.fiberTrivialization_weight, weak, ← mul_div_assoc]
  exact (div_le_iff₀ (zero_lt_one.trans_le (one_le_degree p))).mpr h

private theorem convolution_scale {n : Fin 2} {j : Fin 3} (k l : ℤ) (z : ℂ) (hz : ‖z‖=1) :
    ‖lpOneAlg.single (E:=WeightedScalar ℂ weak) (.mode n j (k+l)) z‖ ≤ geom k * geom l := by
  apply scaled
  rw [hz, one_mul]
  exact (geom_add k l).trans (le_mul_of_one_le_right (by unfold geom; positivity) (one_le_degree _))

theorem atom_bound (i j : Slot) : ‖atom i j‖ ≤ w i*w j := by
  cases i with
  | frequency =>
    cases j with
    | frequency | rate => norm_num [atom,select,w]
    | mode n j k =>
      change ‖lpOneAlg.single (E:=WeightedScalar ℂ weak) (.mode n j k) (Complex.I*(k:ℂ))‖ ≤ 1*geom k
      apply scaled
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,w,degree]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (w_pos (.mode n j k)).le
  | rate =>
    cases j with
    | frequency | rate => norm_num [atom,select,w]
    | mode n j k =>
      change ‖lpOneAlg.single (E:=WeightedScalar ℂ weak) (.mode n j k) (n.val:ℂ)‖ ≤ 1*geom k
      apply scaled
      have hn : (n.val:ℝ) ≤ 1 := by exact_mod_cast (show n.val ≤ 1 by omega)
      rw [Complex.norm_natCast,one_mul,mul_comm]; exact mul_le_mul_of_nonneg_left
        (hn.trans (one_le_degree _)) (w_pos (.mode n j k)).le
  | mode n i k =>
    cases j with
    | frequency | rate => simp [atom,select,w,geom]; positivity
    | mode m j l =>
      have trivial : 0 ≤ w (.mode n i k)*w (.mode m j l) :=
        mul_nonneg (w_pos _).le (w_pos _).le
      by_cases lev : n.val+m.val<2
      · by_cases xz : i=0 ∧ j=2
        · simpa only [atom,select,dite_eq_left lev,ite_eq_left xz,w] using
            (convolution_scale (n:=⟨_,lev⟩) (j:=1) k l 1 norm_one)
        · by_cases xy : i=0 ∧ j=1
          · simpa only [atom,select,dite_eq_left lev,ite_eq_right xz,ite_eq_left xy,w] using
              (convolution_scale (n:=⟨_,lev⟩) (j:=2) k l (-1) (by simp))
          · simpa only [atom,select,dite_eq_left lev,ite_eq_right xz,ite_eq_right xy,norm_zero] using trivial
      · simpa only [atom,select,dite_eq_right lev,norm_zero] using trivial

private theorem row_o (i j : Slot) : ‖atom i j‖ ≤ w i *
    FiberTrivialization.weight (E:=WeightedScalar ℂ w) j := by
  simpa [WeightedScalar.fiberTrivialization_weight] using atom_bound i j

def rowAction (i : Slot) : State →L[ℂ] Rows :=
  lpOneAlg.liftCLM (atom i) (w i) (row_o i)

private theorem rows_o (i : Slot) : ‖rowAction i‖ ≤ 1 *
    FiberTrivialization.weight (E:=WeightedScalar ℂ w) i := by
  rw [one_mul,WeightedScalar.fiberTrivialization_weight,rowAction]
  apply lpOneAlg.norm_liftCLM_le
  exact (w_pos i).le

def quadratic : State →L[ℂ] State →L[ℂ] Rows :=
  lpOneAlg.liftCLM rowAction 1 rows_o

theorem quadratic_norm : ‖quadratic‖ ≤ 1 :=
  lpOneAlg.norm_liftCLM_le _ rows_o zero_le_one

theorem quadratic_single (i j : Slot) :
    quadratic (lpOneAlg.single i 1) (lpOneAlg.single j 1) = atom i j := by
  simp [quadratic,rowAction]

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
