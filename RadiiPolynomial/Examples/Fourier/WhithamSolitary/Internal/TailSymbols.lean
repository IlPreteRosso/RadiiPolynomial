import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteModel
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic

private theorem tanh_bounds {x : ℝ} (hx : 0<x) : 0≤Real.tanh x ∧ Real.tanh x≤1 := by
  rw [Real.tanh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  constructor
  · apply div_nonneg (sub_nonneg.mpr h);positivity
  · rw [div_le_iff₀ (by positivity)];linarith [Real.exp_pos (-x)]

private theorem tanh_49_50 {x : ℝ} (hx : 15≤x) : 49/50≤Real.tanh x := by
  have h16 : 16 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : 99 ≤ Real.exp x*Real.exp x := by nlinarith [sq_nonneg (Real.exp x-16)]
  have h : 99*Real.exp (-x) ≤ Real.exp x := by
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr hsq
  rw [Real.tanh_eq,le_div_iff₀ (by positivity)]
  linarith

private theorem add_inverse (m c : ℝ) (hc : c≠0) (hm : m-c≠0) :
    1/(m-c)+1/c=(1/(m-c))*m/c := by field_simp; ring

theorem gravity_tail_symbols {q : ℝ} (hq : 49≤q) :
    |1/(whithamSymbol 0 q-11/10)| ≤ 70/67 ∧
    |1/(whithamSymbol 0 q-11/10)+1/(11/10)| ≤ (70/67)*(1/7)/(11/10) := by
  have hp : 0<q := by linarith
  let m:=whithamSymbol 0 q
  have hm : 0≤m := by simp [m,whithamSymbol,hp.ne',Real.sqrt_nonneg]
  have h7 : m≤1/7 := by
    simp only [m,whithamSymbol,ite_eq_right hp.ne',zero_mul,add_zero,mul_one]
    rw [Real.sqrt_le_left (by norm_num),div_le_iff₀ hp]
    linarith [(tanh_bounds hp).2]
  change |1/(m-11/10)|≤_ ∧ |1/(m-11/10)+1/(11/10)|≤_
  have hn : m-11/10<0 := by linarith
  have hd : |m-11/10|=11/10-m := by rw [abs_of_neg hn];ring
  have hL : |1/(m-11/10)|≤70/67 := by
    rw [abs_div,abs_one,hd,div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hL,?_⟩
  have he : 1/(m-11/10)+1/(11/10)=(1/(m-11/10))*m/(11/10) := add_inverse m _ (by norm_num) hn.ne
  rw [he,abs_div,abs_mul,abs_of_nonneg hm,abs_of_pos (by norm_num : (0:ℝ)<11/10)]
  exact div_le_div_of_nonneg_right (mul_le_mul hL h7 hm (by norm_num)) (by norm_num)

theorem capillary_tail_symbol {q : ℝ} (hq : 15≤q) :
    |1/(whithamSymbol 3 q-4/5)| ≤ 5/29 := by
  have hp : 0<q := by linarith
  have ht := tanh_49_50 hq
  have h : (33/5:ℝ) ≤ whithamSymbol 3 q := by
    unfold whithamSymbol;rw [ite_eq_right hp.ne']
    apply Real.le_sqrt_of_sq_le
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have ha := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ)≤1+3*q^2)
    nlinarith [mul_nonneg (show 0≤q-15 by linarith) hp.le]
  rw [abs_div,abs_one,abs_of_pos (by linarith : 0<whithamSymbol 3 q-4/5),div_le_iff₀ (by linarith)]
  linarith

theorem sampled_gravity {j : ℕ} (hj : 800<j) :
    |1/(whithamSymbol 0 (cellFrequency 50 j)-11/10)|≤70/67 ∧
    |1/(whithamSymbol 0 (cellFrequency 50 j)-11/10)+1/(11/10)|≤(70/67)*(1/7)/(11/10) := by
  apply gravity_tail_symbols
  unfold cellFrequency;push_cast
  have h : (801:ℝ)≤j := by exact_mod_cast hj
  nlinarith [mul_nonneg (sub_nonneg.mpr h) Real.pi_nonneg,Real.pi_gt_d2]

theorem sampled_capillary {j : ℕ} (hj : 500<j) :
    |1/(whithamSymbol 3 (cellFrequency 100 j)-4/5)|≤5/29 := by
  apply capillary_tail_symbol
  unfold cellFrequency;push_cast
  have h : (501:ℝ)≤j := by exact_mod_cast hj
  nlinarith [mul_nonneg (sub_nonneg.mpr h) Real.pi_nonneg,Real.pi_gt_three]

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
