import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadReturn

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleNormLemmas

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.HeadLimits

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.StageLift

/-! The nominal signed Fourier tail at each sampled Taylor order.
Both scalar denominator lower bounds are kept. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle RadiiPolynomial RadiiPolynomial.lpOneAlg

def nominalOmega (v : Array GI) : ℝ := (frequency v:ℝ)/(scale:ℝ)
def nominalEll (v : Array GI) : ℝ := (exponent v:ℝ)/(scale:ℝ)

theorem nominal_den_eq (v : Array GI) (n : ℕ) (k : ℤ) :
    denominator (nominalOmega v) (nominalEll v) n k=tailSymbol v n k := by
  apply Complex.ext <;>
    simp [denominator,nominalOmega,nominalEll,tailSymbol,
      Complex.mul_re,Complex.mul_im,Complex.div_re] <;>
    field_simp [show (scale:ℝ)≠0 by norm_num [scale]]

private theorem res_omega_positive (o : Label) : 0<frequency (center o) := by
  have h := (tables_checked o).2.2.1
  exact (by norm_num [scale] : (0:ℤ)<2*(scale:ℤ)).trans h

private theorem res_omega_lower (o : Label) (n : ℕ) (k : ℤ) :
    (k.natAbs:ℝ)*(frequency (center o):ℝ)/(scale:ℝ)≤
      ‖tailSymbol (center o) n k‖ := imag_lower _ _ _ (res_omega_positive o)

private theorem res_rate_lower (o : Label) (n : ℕ) (k : ℤ) :
    (n:ℝ)*((exponent (center o)).natAbs:ℝ)/(scale:ℝ)≤
      ‖tailSymbol (center o) n k‖ := by
  have hs : (0:ℝ)≤scale:=Nat.cast_nonneg _
  apply (Complex.abs_re_le_norm _).trans_eq'
  have h : ((exponent (center o)).natAbs:ℝ)=|(exponent (center o):ℝ)| := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [h]
  simp [tailSymbol,abs_div,abs_mul,abs_of_nonneg hs]

private theorem tail_mode {p : Fin 3×ℤ} (h : flatHead p=none) : 100<p.2.natAbs := by
  by_contra hf
  simp [flatHead,not_lt.mp hf] at h

def tailReturnSymbol (o : Label) (n : ℕ) (p : Fin 3×ℤ) : ℂ :=
  (tailSymbol (center o) n p.2)⁻¹

theorem tail_return_nonzero (o : Label) (n : ℕ) (p : Fin 3×ℤ)
    (hp : flatHead p=none) : tailReturnSymbol o n p≠0 := by
  apply inv_ne_zero
  apply norm_pos_iff.mp
  apply (res_omega_lower o n p.2).trans_lt'
  have hK := tail_mode hp
  have hf : (0:ℝ)<frequency (center o):=by exact_mod_cast res_omega_positive o
  exact div_pos (mul_pos (by exact_mod_cast lt_trans (by decide : 0<100) hK) hf) (by norm_num [scale])

theorem tail_return_weak_column (o : Label) (n : ℕ) (p : Fin 3×ℤ) :
    ‖diagonalAtom chartNu (tailReturnSymbol o n) p‖≤
      ((scale:ℝ)/(frequency (center o):ℝ))*weakWeight chartNu p := by
  have hf : (0:ℝ)<frequency (center o) := by exact_mod_cast res_omega_positive o
  have hs : (0:ℝ)<scale := by norm_num [scale]
  by_cases hp : flatHead p=none
  · have hk := tail_mode hp
    have hk' : (1:ℝ)≤(p.2.natAbs:ℝ) := by exact_mod_cast (show 1≤p.2.natAbs by omega)
    have eqabs : (p.2.natAbs:ℝ)=|(p.2:ℝ)| := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    have hdeg : degree p=(p.2.natAbs:ℝ) := by rw [degree,←eqabs,max_eq_right hk']
    have hpD : 0<(p.2.natAbs:ℝ) := zero_lt_one.trans_le hk'
    have hBound : ‖tailReturnSymbol o n p‖≤(scale:ℝ)/(frequency (center o):ℝ)/(p.2.natAbs:ℝ) := by
      rw [tailReturnSymbol,norm_inv]
      have h := res_omega_lower o n p.2
      have he : (0:ℝ)<(p.2.natAbs:ℝ)*(frequency (center o):ℝ)/(scale:ℝ) :=
        div_pos (mul_pos hpD hf) hs
      calc
        _ ≤ ((p.2.natAbs:ℝ)*(frequency (center o):ℝ)/(scale:ℝ))⁻¹ :=
          by simpa only [one_div] using one_div_le_one_div_of_le he h
        _ = _ := by field_simp [hs.ne',hf.ne',hpD.ne']
    rw [diagonalAtom,ite_eq_left hp,norm_single,WeightedScalar.fiberTrivialization_weight,weakWeight,hdeg]
    have hx := mul_le_mul_of_nonneg_right hBound
      (show 0≤flatWeight chartNu p from pow_nonneg chartNu.coe_pos.le _)
    refine hx.trans_eq ?_
    ring
  · rw [diagonalAtom,ite_eq_right hp,single_smul,zero_smul,norm_zero]
    exact mul_nonneg (div_nonneg hs.le hf.le) (PosWeight.weight_pos (w:=weakWeight chartNu) p).le

theorem tail_return_strong_symbol (o : Label) (n : ℕ) (p : Fin 3×ℤ)
    (hp : flatHead p=none) :
    ‖tailReturnSymbol o n p‖≤(tailDivisorBound (center o) n:ℝ) := by
  have hf : (0:ℝ)<frequency (center o):=by exact_mod_cast res_omega_positive o
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hk : (101:ℝ)≤(p.2.natAbs:ℝ) := by exact_mod_cast (show 101≤p.2.natAbs from tail_mode hp)
  have hω : (101:ℝ)*(frequency (center o):ℝ)/(scale:ℝ)≤‖tailSymbol (center o) n p.2‖ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hf.le) hs.le).trans
      (res_omega_lower o n p.2)
  have hm : (((denomLower (center o) n):ℕ):ℝ)/(scale:ℝ)≤‖tailSymbol (center o) n p.2‖ := by
    have hf' : ((frequency (center o)).natAbs:ℝ)=(frequency (center o):ℝ) := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (res_omega_positive o)]
    simp only [denomLower,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat,hf']
    rw [←max_div_div_right hs.le]
    exact max_le (by simpa [mul_comm] using hω) (by simpa [mul_comm] using res_rate_lower o n p.2)
  have hLower : (0:ℝ)<denomLower (center o) n := by
    have h : (0:ℕ)<(frequency (center o)).natAbs := by
      exact Int.natAbs_pos.mpr (res_omega_positive o).ne'
    exact_mod_cast (Nat.mul_pos h (by decide : 0<101)).trans_le
      (le_max_left _ ((exponent (center o)).natAbs*n))
  rw [tailReturnSymbol,norm_inv]
  have h := one_div_le_one_div_of_le (div_pos hLower hs) hm
  simpa [one_div,div_inv_eq_mul,tailDivisorBound,Rat.cast_div,Rat.cast_natCast,div_eq_mul_inv] using h

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
