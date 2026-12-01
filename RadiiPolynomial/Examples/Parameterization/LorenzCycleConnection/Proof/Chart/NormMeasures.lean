import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleNormLemmas

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.DefectSemantics

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.CenterBounds

/-! Exact rational outward Fourier weights and Gaussian moduli in the
chart's numerical gates. -/
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
noncomputable section
set_option maxRecDepth 4096

private theorem grid_index {k : ℤ} (hk : k.natAbs≤300) :
    (k+300).toNat < 601 ∧ ((k+300).toNat:ℤ)-300=k := by omega

theorem up_at {k : ℤ} (hk : k.natAbs≤300) :
    up k = weightUp k := by
  have h := grid_index hk
  have e := RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup
    (fun i : Fin 601 => ⌈intWeightScaled ((i.val:ℤ)-300)⌉₊)
    ⟨(k+300).toNat,h.1⟩
  change up k = ⌈intWeightScaled (((k+300).toNat:ℤ)-300)⌉₊ at e
  rw [h.2] at e
  exact e
theorem up_sound {k : ℤ} (hk : k.natAbs≤300) :
    nu k ≤ (up k:ℝ)/massGrid := by
  rw [up_at hk]
  exact weight_majorant _

theorem down_sound {k : ℤ} (hk : k.natAbs≤300) :
    (down k:ℝ)/massGrid ≤ nu k := by
  have h := grid_index hk
  have e := RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup
    (fun i : Fin 601 => ⌊intWeightScaled ((i.val:ℤ)-300)⌋₊)
    ⟨(k+300).toNat,h.1⟩
  change down k = ⌊intWeightScaled (((k+300).toNat:ℤ)-300)⌋₊ at e
  rw [h.2] at e
  rw [e]
  have hp : (0:ℚ)<massGrid := by norm_num [massGrid]
  have hl : ((⌊intWeightScaled k⌋₊:ℕ):ℚ) ≤ intWeightScaled k :=
    Nat.floor_le (by unfold intWeightScaled; positivity)
  have hq : (((⌊intWeightScaled k⌋₊:ℕ):ℚ)/(massGrid:ℚ))≤(103/100:ℚ)^k.natAbs := by
    apply (div_le_iff₀ hp).mpr
    simpa [intWeightScaled,mul_comm] using hl
  let l : ℚ := ((⌊intWeightScaled k⌋₊:ℕ):ℚ)/(massGrid:ℚ)
  let r : ℚ := (103/100:ℚ)^k.natAbs
  have he : (l:ℝ)≤(r:ℝ) := Rat.cast_le.mpr hq
  dsimp only [l,r] at he
  push_cast at he
  exact he

theorem exactCap_sound (z : GI) : ‖(z:ℂ)‖≤(exactCap z:ℝ) := by
  apply gaussian_modulus_bound
  let n := z.re.natAbs^2+z.im.natAbs^2
  have hcast : (n:ℤ)=z.norm := by
    dsimp only [n]
    push_cast
    simp [sq_abs,Zsqrtd.norm]
    ring
  rw [←hcast]
  norm_cast
  change n≤(if Nat.sqrt n*Nat.sqrt n=n then Nat.sqrt n else Nat.sqrt n+1)^2
  split
  next h => simp [pow_two,h]
  next _ => exact (Nat.lt_succ_sqrt' n).le

theorem taxicabCap_sound (z : GI) : ‖(z:ℂ)‖≤((z.re.natAbs+z.im.natAbs:ℕ):ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  rw [GaussianInt.re_toComplex,GaussianInt.im_toComplex]
  push_cast
  norm_cast
  simp []

theorem productWeight_bound {k : ℤ} (hk : k.natAbs≤300) (z : GI) (D : ℕ)
    (hD : 0<D) :
    nu k*‖(z:ℂ)/(D:ℂ)‖≤((up k*exactCap z:ℕ):ℝ)/((massGrid*D:ℕ):ℝ) := by
  rw [norm_div,Complex.norm_natCast]
  refine (mul_le_mul (up_sound hk)
    (div_le_div_of_nonneg_right (exactCap_sound z) (Nat.cast_nonneg D))
    (by positivity) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
  push_cast
  ring

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
