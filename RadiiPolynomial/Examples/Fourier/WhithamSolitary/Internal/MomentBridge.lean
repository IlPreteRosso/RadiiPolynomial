import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PackedRows
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PeriodicHead

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open Finset RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators Matrix

private def modeAt (N : ℕ) (u : Array ℤ) (k : ℕ) : ℤ :=
  if k ≤ N then u[k]?.getD 0 else 0

/-- Shift the even extension of the center so its leftmost mode is at index zero. -/
def evenTable (N : ℕ) (u : Array ℤ) : Array ℤ :=
  Array.ofFn fun t : Fin (2*N+1) => modeAt N u (((t.val : ℤ) - N).natAbs)

/-- The two reflected readouts coincide at zero, where they are counted once. -/
def momentNumerator (N : ℕ) (c : Array ℤ) (j : ℕ) : ℤ :=
  c[N+j]?.getD 0 + if j = 0 then 0 else c[N-j]?.getD 0

private theorem entry_evenTable (N : ℕ) (u : Array ℤ) (depth : ℕ)
    (hdepth : 2*N < 2^depth) (t : ℕ) :
    entry (evenTable N u) depth t = modeAt N u (((t : ℤ) - N).natAbs) := by
  by_cases ht : t < 2*N+1
  · have hsmall : t < 2^depth := by omega
    simp [entry, hsmall, evenTable, ht]
  · have hm : N < ((t : ℤ) - N).natAbs := by omega
    have he : (evenTable N u)[t]? = none :=
      Array.getElem?_eq_none (by simpa [evenTable] using Nat.le_of_not_gt ht)
    simp [entry, he, modeAt, Nat.not_le_of_gt hm]

private theorem row_product_coefficient (N : ℕ) (a u c : Array ℤ) (depth bits : ℕ)
    (ha : a.size = N+1) (hdepth : 2*N < 2^depth)
    (hcheck : checkedRow a (evenTable N u) c depth bits = true) (n : ℕ) :
    entry c depth n = ∑ k : Fin (N+1), a[k.val]?.getD 0 *
      modeAt N u (((n : ℤ) - k.val - N).natAbs) := by
  let f (k : ℕ) := entry a depth k * modeAt N u (((n : ℤ) - k - N).natAbs)
  rw [row_coeff_identity a (evenTable N u) c depth bits hcheck]
  calc
    _ = ∑ k ∈ range (n+1), f k := by
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      rw [entry_evenTable N u depth hdepth]
      have hc : ((n-k : ℕ) : ℤ) = (n : ℤ)-k := by omega
      simp only [f, hc]
    _ = ∑ k ∈ range (max n N+1), f k := by
      apply sum_subset
      · intro k hk
        simp only [mem_range] at hk ⊢
        omega
      · intro k _ hk
        simp only [mem_range] at hk
        have hm : N < ((n : ℤ) - k - N).natAbs := by omega
        simp [f, modeAt, Nat.not_le_of_gt hm]
    _ = ∑ k ∈ range (N+1), f k := by
      symm
      apply sum_subset
      · intro k hk
        simp only [mem_range] at hk ⊢
        omega
      · intro k _ hk
        simp only [mem_range, ← ha] at hk
        simp [f, entry, Array.getElem?_eq_none (Nat.le_of_not_gt hk)]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro k _
      have hk := k.isLt
      have hsmall : k.val < 2^depth := by omega
      simp [f, entry, hsmall]

/-- Read a checked product at a packed index, with the even factor extended by zero. -/
theorem checked_row_readout (N : ℕ) (a u c : Array ℤ) (depth bits : ℕ)
    (ha : a.size = N+1) (hdepth : 2*N < 2^depth)
    (hcheck : checkedRow a (evenTable N u) c depth bits = true)
    (n : ℕ) (hn : n < 2^depth) :
    c[n]?.getD 0 = ∑ k : Fin (N+1), a[k.val]?.getD 0 *
      (if ((n : ℤ) - k.val - N).natAbs ≤ N then
        u[((n : ℤ) - k.val - N).natAbs]?.getD 0
      else 0) := by
  simpa only [entry, ite_eq_left hn, modeAt] using
    row_product_coefficient N a u c depth bits ha hdepth hcheck n

private theorem moment_numerator_eq (N : ℕ) (a u c : Array ℤ) (depth bits : ℕ)
    (ha : a.size = N+1) (hdepth : 2*N < 2^depth)
    (hcheck : checkedRow a (evenTable N u) c depth bits = true) (j : Fin (N+1)) :
    momentNumerator N c j.val = ∑ k : Fin (N+1), a[k.val]?.getD 0 *
      (modeAt N u (((k.val : ℤ) - j.val).natAbs) +
        if j.val = 0 then 0 else modeAt N u (k.val+j.val)) := by
  have hj := j.isLt
  have hplus := row_product_coefficient N a u c depth bits ha hdepth hcheck (N+j.val)
  have hminus := row_product_coefficient N a u c depth bits ha hdepth hcheck (N-j.val)
  have hpos : N+j.val < 2^depth := by omega
  have hneg : N-j.val < 2^depth := by omega
  have hp (k : Fin (N+1)) :
      (((N+j.val : ℕ) : ℤ) - k.val - N).natAbs = ((k.val : ℤ) - j.val).natAbs := by
    rw [show (((N+j.val : ℕ) : ℤ) - k.val - N) = -((k.val : ℤ) - j.val) by omega,
      Int.natAbs_neg]
  have hm (k : Fin (N+1)) :
      (((N-j.val : ℕ) : ℤ) - k.val - N).natAbs = k.val+j.val := by
    rw [show (((N-j.val : ℕ) : ℤ) - k.val - N) = -((k.val+j.val : ℕ) : ℤ) by omega,
      Int.natAbs_neg, Int.natAbs_natCast]
  simp only [entry, ite_eq_left hpos, hp] at hplus
  simp only [entry, ite_eq_left hneg, hm] at hminus
  unfold momentNumerator
  rw [hplus, hminus]
  by_cases hz : j.val = 0
  · simp [hz]
  · simp only [ite_eq_right hz]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    exact (mul_add _ _ _).symm

private theorem decodeMode (p : WaveData) (u : Array ℤ) (Ud : ℕ)
    (hu : ∀ k : Fin (p.order+1), (u[k.val]! : ℚ)/(Ud : ℚ) = p.projected k) (k : ℕ) :
    (modeAt p.order u k : ℚ)/(Ud : ℚ) =
      if h : k < p.order+1 then p.projected ⟨k,h⟩ else 0 := by
  split_ifs with hk
  · have hle : k ≤ p.order := by omega
    simpa [modeAt, hle, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hu ⟨k,hk⟩
  · have hn : ¬ k ≤ p.order := by omega
    simp [modeAt, hn]

private theorem decodeEntry (p : WaveData) (u : Array ℤ) (Ud : ℕ)
    (hu : ∀ k : Fin (p.order+1), (u[k.val]! : ℚ)/(Ud : ℚ) = p.projected k) (k j : ℕ) :
    ((modeAt p.order u (((k : ℤ)-j).natAbs) +
      if j = 0 then 0 else modeAt p.order u (k+j) : ℤ) : ℚ)/(Ud : ℚ) = rationalEntry p k j := by
  unfold rationalEntry
  change _ = (if h : ((k : ℤ)-j).natAbs < p.order+1 then p.projected ⟨_,h⟩ else 0) +
    if j = 0 then 0 else if h : k+j < p.order+1 then p.projected ⟨_,h⟩ else 0
  by_cases hj : j = 0 <;> simp [hj, add_div, decodeMode p u Ud hu]

theorem rowMoment_of_checked_row (p : WaveData)
    (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) (power : ℕ) (i j : Fin (p.order+1))
    (a u c : Array ℤ) (Bd Ud depth bits : ℕ) (ha : a.size = p.order+1)
    (hdepth : 2*p.order < 2^depth)
    (hrow : ∀ k : Fin (p.order+1), (a[k.val]! : ℚ)/(Bd : ℚ) = B i k * (k.val : ℚ)^power)
    (hu : ∀ k : Fin (p.order+1), (u[k.val]! : ℚ)/(Ud : ℚ) = p.projected k)
    (hcheck : checkedRow a (evenTable p.order u) c depth bits = true) :
    (momentNumerator p.order c j.val : ℚ)/((Bd : ℚ)*(Ud : ℚ)) = rowMoment p B power i j := by
  rw [moment_numerator_eq p.order a u c depth bits ha hdepth hcheck]
  unfold rowMoment
  simp only [Int.cast_sum, sum_div, Int.cast_mul]
  apply sum_congr rfl
  intro k _
  rw [← div_mul_div_comm, decodeEntry p u Ud hu]
  have hr : (a[k.val]?.getD (0 : ℤ) : ℚ)/(Bd : ℚ) = B i k * (k.val : ℚ)^power := by
    have hk : k.val < a.size := by simpa only [ha] using k.isLt
    rw [Array.getElem?_eq_some_getElem! a k.val hk, Option.getD_some]
    exact hrow k
  exact congrArg (fun x : ℚ => x * rationalEntry p k.val j.val) hr

example : checkedRow #[2, -3] (evenTable 1 #[5, 7]) #[14, -11, -1, -21] 2 12 = true ∧
    momentNumerator 1 #[14, -11, -1, -21] 0 = -11 ∧
    momentNumerator 1 #[14, -11, -1, -21] 1 = 13 := by
  decide +kernel

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
