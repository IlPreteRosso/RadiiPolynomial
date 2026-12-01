import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.ChartPackedRows

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Shooting.CenterBounds

/-! The fixed radix is signed and no extracted chart product has a
coefficient large enough to carry into an adjacent digit. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

theorem chart_entries_small :
    ∀ (o : Label) (n : Fin 23) (j : Fin 3) (k : Width),
      |(approx (chartData o) n.val j.val ((k.val:ℤ)-100)).re|≤2^86 ∧
      |(approx (chartData o) n.val j.val ((k.val:ℤ)-100)).im|≤2^86 := by
  intro o
  cases o <;> native_decide

private theorem chart_abs_le (o : Label) (j : Fin 3) (p : ℕ) :
    |((chartPoly (chartData o) j.val).coeff p).re|≤2^86 ∧
    |((chartPoly (chartData o) j.val).coeff p).im|≤2^86 := by
  rw [coeff_chartPoly]
  split
  next h => exact chart_entries_small o ⟨p/401,h.1⟩ j ⟨p%401,h.2⟩
  next _ => norm_num

private theorem chart_degree (o : Label) (j : ℕ) (p : ℕ) (hp : 23*401≤p) :
    (chartPoly (chartData o) j).coeff p=0 := by
  rw [coeff_chartPoly,ite_eq_right]
  omega

private def reHom : GI→+ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imHom : GI→+ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem small_mul (a b : GI)
    (ha : |a.re|≤2^86 ∧ |a.im|≤2^86) (hb : |b.re|≤2^86 ∧ |b.im|≤2^86) :
    |(a*b).re|≤2^173 ∧ |(a*b).im|≤2^173 := by
  rw [Zsqrtd.re_mul,Zsqrtd.im_mul,neg_one_mul]
  rw [mul_comm a.im b.re]
  have H (x y : ℤ) (hx : |x|≤2^86) (hy : |y|≤2^86) :
      |x*y|≤(2:ℤ)^86*(2:ℤ)^86 := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by norm_num)
  have hsum : (2:ℤ)^86*2^86+2^86*2^86≤2^173 := by norm_num
  constructor
  · rw [neg_mul,←sub_eq_add_neg]
    exact (abs_sub _ _).trans ((add_le_add (H _ _ ha.1 hb.1) (H _ _ ha.2 hb.2)).trans hsum)
  · exact (abs_add_le _ _).trans ((add_le_add (H _ _ ha.1 hb.2) (H _ _ hb.1 ha.2)).trans hsum)

theorem safe_chartProduct (o : Label) (j : Fin 3) :
    safe (chartPoly (chartData o) 0*chartPoly (chartData o) j.val) := by
  intro p
  let a := chartPoly (chartData o) 0
  let b := chartPoly (chartData o) j.val
  let s := fun q : ℕ×ℕ => a.coeff q.1*b.coeff q.2
  have hb (q : ℕ×ℕ) := small_mul _ _ (chart_abs_le o 0 q.1) (chart_abs_le o j q.2)
  have hsum : (a*b).coeff p=∑ q∈antidiagonal p,s q := GPoly.coeff_mul_rows a b p
  by_cases hp : p<2*(23*401)
  · have hbR : |(∑ q∈antidiagonal p,s q).re|≤2^190 := by
      change |reHom (∑ q∈antidiagonal p,s q)|≤_
      rw [map_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _q∈antidiagonal p,(2:ℤ)^173 := sum_le_sum fun q _=> (hb q).1
        _ = ((p+1:ℕ):ℤ)*(2:ℤ)^173 := by rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
        _ ≤ 2^190 := by
          have he : ((p+1:ℕ):ℤ) ≤ 18500 := by exact_mod_cast (show p+1≤18500 by omega)
          exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)
    have hbI : |(∑ q∈antidiagonal p,s q).im|≤2^190 := by
      change |imHom (∑ q∈antidiagonal p,s q)|≤_
      rw [map_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _q∈antidiagonal p,(2:ℤ)^173 := sum_le_sum fun q _=> (hb q).2
        _ = ((p+1:ℕ):ℤ)*(2:ℤ)^173 := by rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]
        _ ≤ 2^190 := by
          have he : ((p+1:ℕ):ℤ) ≤ 18500 := by exact_mod_cast (show p+1≤18500 by omega)
          exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (by norm_num)
    rw [hsum]
    have h1:=abs_le.mp hbR
    have h2:=abs_le.mp hbI
    norm_num [radix,workBits] at *
    omega
  · have hs : (∑ q∈antidiagonal p,s q)=0 := by
      apply sum_eq_zero
      intro q hq
      have he:=mem_antidiagonal.mp hq
      dsimp [s,a,b]
      by_cases hh : 23*401≤q.1
      · rw [chart_degree o 0 _ hh,zero_mul]
      · rw [chart_degree o j _ (by omega),mul_zero]
    rw [hsum,hs]
    norm_num [radix,workBits]

theorem chartPacked_is_product (o : Label) (j : Fin 3) (p : Fin (45*401)) :
    (productValues (chartData o) j.val)[p.val]! =
      (chartPoly (chartData o) 0*chartPoly (chartData o) j.val).coeff p.val := by
  have h := GPoly.decode (safe_chartProduct o j) (45*401) p.val p.isLt
  rw [GPoly.eval_mul,eval_chartPoly,eval_chartPoly] at h
  rw [productValues]
  rw [RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Shooting.listTable_lookup]
  exact h

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Budget
