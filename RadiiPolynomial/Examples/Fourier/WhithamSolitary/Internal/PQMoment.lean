import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQFormula
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.ActualBounds

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators Matrix

private theorem adjacent_center_decode (p : WaveData) (u : Array ℤ) (Ud k j : ℕ)
    (hu : ∀ l : Fin (p.order+1), (u[l.val]! : ℚ)/(Ud : ℚ) = p.projected l)
    (hj : p.order < j) :
    ((if ((k : ℤ)-j).natAbs ≤ p.order then u[((k : ℤ)-j).natAbs]?.getD 0 else 0 : ℤ) : ℚ) /
      (Ud : ℚ) = rationalEntry p k j := by
  unfold rationalEntry
  let t := ((k : ℤ)-j).natAbs
  have hn : ¬ k+j < p.order+1 := by omega
  change _ = (if h : t < p.order+1 then p.projected ⟨t,h⟩ else 0) +
    if j=0 then 0 else if h : k+j < p.order+1 then p.projected ⟨k+j,h⟩ else 0
  simp only [dite_eq_right hn, ite_self, add_zero]
  by_cases ht : t < p.order+1
  · have hle : t ≤ p.order := by omega
    simpa [t, ht, hle, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hu ⟨t,ht⟩
  · have hle : ¬ t ≤ p.order := by omega
    change ((if t ≤ p.order then u[t]?.getD 0 else 0 : ℤ) : ℚ)/(Ud : ℚ) = _
    simp [ht, hle]

/-- Above the head, the `N+j` coefficient alone decodes the row moment. -/
theorem pq_moment_of_checked_row (p : WaveData)
    (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) (power : ℕ) (i : Fin (p.order+1))
    (j : ℕ) (a u c : Array ℤ) (Bd Ud depth bits : ℕ) (ha : a.size = p.order+1)
    (hdepth : 2*p.order < 2^depth) (hj : p.order < j) (hindex : p.order+j < 2^depth)
    (hrow : ∀ k : Fin (p.order+1), (a[k.val]! : ℚ)/(Bd : ℚ) = B i k * (k.val : ℚ)^power)
    (hu : ∀ k : Fin (p.order+1), (u[k.val]! : ℚ)/(Ud : ℚ) = p.projected k)
    (hcheck : checkedRow a (evenTable p.order u) c depth bits = true) :
    (c[p.order+j]?.getD 0 : ℚ)/((Bd : ℚ)*(Ud : ℚ)) =
      ∑ k : Fin (p.order+1), B i k * (k.val : ℚ)^power * rationalEntry p k.val j := by
  rw [checked_row_readout p.order a u c depth bits ha hdepth hcheck (p.order+j) hindex]
  simp only [Int.cast_sum, Finset.sum_div, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hoffset : (((p.order+j : ℕ) : ℤ)-k.val-p.order).natAbs = ((k.val : ℤ)-j).natAbs := by
    rw [show (((p.order+j : ℕ) : ℤ)-k.val-p.order) = -((k.val : ℤ)-j) by omega, Int.natAbs_neg]
  have hmem : k.val < a.size := by simpa only [ha] using k.isLt
  rw [hoffset, ← div_mul_div_comm, adjacent_center_decode p u Ud k.val j hu hj,
    Array.getElem?_eq_some_getElem! a k.val hmem, Option.getD_some, hrow k]

private theorem actual_pq_moments (w : WaveCase) (i : Fin (w.data.order+1)) (j : ℕ)
    (hj : w.data.order < j) (hwide : j ≤ 2*w.data.order) :
    let d := prepared w
    let r := products d i.val
    (r.c0[w.data.order+j]?.getD 0 : ℚ)/((w.bd : ℚ)*(w.ud : ℚ)) = extendedMoment w 0 i j ∧
      (r.c2[w.data.order+j]?.getD 0 : ℚ)/((w.bd : ℚ)*(w.ud : ℚ)) = extendedMoment w 2 i j := by
  let d := prepared w
  let r := products d i.val
  have horder : d.order = w.data.order := by simp only [d, prepared]
  have hnums : d.matrixNums = w.matrixNums := by simp only [d, prepared]
  have heven : d.even = evenTable w.data.order (centerNums w) := by simp only [d, prepared]
  have h0size : r.a0.size = w.data.order+1 := by
    simp only [r, products, inputRow, Array.size_ofFn, horder]
  have h2size : r.a2.size = w.data.order+1 := by
    change (powerRow r.a0).size = _
    simp only [powerRow, Array.size_mapIdx, h0size]
  have h0 (k : Fin (w.data.order+1)) :
      (r.a0[k.val]! : ℚ)/(w.bd : ℚ) = caseMatrix w i k := by
    have hk : k.val < d.order+1 := by simpa only [horder] using k.isLt
    have hread : (inputRow d i.val)[k.val]! = d.matrixNums[i.val+(d.order+1)*k.val]! := by
      simp [inputRow, hk]
    change ((inputRow d i.val)[k.val]! : ℚ)/(w.bd : ℚ) = _
    rw [hread, horder, hnums]
    exact matrix_exact w i k
  have h2 (k : Fin (w.data.order+1)) :
      (r.a2[k.val]! : ℚ)/(w.bd : ℚ) = caseMatrix w i k * (k.val : ℚ)^2 := by
    have hk : k.val < r.a0.size := by simpa only [h0size] using k.isLt
    have hread : (powerRow r.a0)[k.val]! = (k.val : Int)^2 * r.a0[k.val]! := by
      simp [powerRow, hk]
    change ((powerRow r.a0)[k.val]! : ℚ)/(w.bd : ℚ) = _
    rw [hread]
    push_cast
    rw [mul_div_assoc, h0, mul_comm]
  have hmax : 3*w.data.order < 2^packDepth := by cases w <;> decide +kernel
  have hdepth : 2*w.data.order < 2^packDepth := by omega
  have hindex : w.data.order+j < 2^packDepth := by omega
  have hc : checkedRow r.a0 d.even r.c0 packDepth packBits = true ∧
      checkedRow r.a2 d.even r.c2 packDepth packBits = true := actual_products_checked w i
  rw [heven] at hc
  exact ⟨pq_moment_of_checked_row w.data (caseMatrix w) 0 i j r.a0 (centerNums w) r.c0
      w.bd w.ud packDepth packBits h0size hdepth hj hindex
      (fun k => by simpa only [pow_zero, mul_one] using h0 k) (center_exact w) hc.1,
    pq_moment_of_checked_row w.data (caseMatrix w) 2 i j r.a2 (centerNums w) r.c2
      w.bd w.ud packDepth packBits h2size hdepth hj hindex h2 (center_exact w) hc.2⟩

theorem actual_pq_moment0 (w : WaveCase) (i : Fin (w.data.order+1)) (j : ℕ)
    (hj : w.data.order < j) (hwide : j ≤ 2*w.data.order) :
    let d := prepared w
    let r := products d i.val
    (r.c0[w.data.order+j]?.getD 0 : ℚ)/((w.bd : ℚ)*(w.ud : ℚ)) = extendedMoment w 0 i j :=
  (actual_pq_moments w i j hj hwide).1

theorem actual_pq_moment2 (w : WaveCase) (i : Fin (w.data.order+1)) (j : ℕ)
    (hj : w.data.order < j) (hwide : j ≤ 2*w.data.order) :
    let d := prepared w
    let r := products d i.val
    (r.c2[w.data.order+j]?.getD 0 : ℚ)/((w.bd : ℚ)*(w.ud : ℚ)) = extendedMoment w 2 i j :=
  (actual_pq_moments w i j hj hwide).2

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
