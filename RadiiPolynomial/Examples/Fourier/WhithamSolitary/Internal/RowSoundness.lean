import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.RowCheck
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.HeadBudget

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary

private theorem inputRow_size (d : RowInputs) (i : Nat) :
    (inputRow d i).size = d.order + 1 := by
  simp [inputRow]

private theorem inputRow_read (d : RowInputs) (i : Nat) (k : Fin (d.order + 1)) :
    (inputRow d i)[k.val]! = d.matrixNums[i + (d.order + 1) * k.val]! := by
  simp [inputRow, k.isLt]

private theorem powerRow_size (a : Array Int) : (powerRow a).size = a.size := by
  simp [powerRow]

private theorem powerRow_read (a : Array Int) (k : Nat) (hk : k < a.size) :
    (powerRow a)[k]! = (k : Int)^2 * a[k]! := by
  simp [powerRow, hk]

/-- Expose the two certified products and the corner checks for a passing row. -/
theorem checked_parts (d : RowInputs) (i : Nat)
    (h : rowCheck d i = true) :
    let r := products d i
    checkedRow r.a0 d.even r.c0 packDepth packBits = true ∧
    checkedRow r.a2 d.even r.c2 packDepth packBits = true ∧
    (List.range (d.order+1)).all (entryCheck d r i) = true := by
  have hi : i ≤ d.order := by
    by_contra hn
    simp only [rowCheck, ite_eq_right hn, Bool.false_eq_true] at h
  rw [rowCheck, ite_eq_left hi] at h
  simp only [Bool.and_eq_true] at h
  dsimp only
  tauto

theorem rowCheck_sound_strong (w : WaveCase) (i : Fin (w.data.order + 1))
    (h : rowCheck (prepared w) i.val = true) (j : Fin (w.data.order + 1)) :
    |rawResidual (caseModel w) w.data (caseMatrix w) i j| ≤
      1/(200*((rowAccuracy w * (w.data.order+1) : Nat) : ℝ)) := by
  let d := prepared w
  let r := products d i.val
  let B := caseMatrix w
  have horder : d.order = w.data.order := by simp only [d, prepared]
  have hnums : d.matrixNums = w.matrixNums := by simp only [d, prepared]
  have hc := checked_parts d i.val h
  change checkedRow r.a0 d.even r.c0 packDepth packBits = true ∧
    checkedRow r.a2 d.even r.c2 packDepth packBits = true ∧
    (List.range (d.order+1)).all (entryCheck d r i.val) = true at hc
  have heven : d.even = evenTable w.data.order (centerNums w) := by
    simp only [d, prepared]
  have h0size : r.a0.size = w.data.order+1 := (inputRow_size d i.val).trans (congrArg (·+1) horder)
  have h2size : r.a2.size = w.data.order+1 := (powerRow_size r.a0).trans h0size
  have h0 (k : Fin (w.data.order+1)) :
      (r.a0[k.val]! : ℚ)/(w.bd : ℚ) = B i k := by
    let k' : Fin (d.order+1) := ⟨k.val, by simpa only [horder] using k.isLt⟩
    change ((inputRow d i.val)[k'.val]! : ℚ)/(w.bd : ℚ) = B i k
    rw [inputRow_read]
    change (d.matrixNums[i.val + (d.order+1) * k.val]! : ℚ) / (w.bd : ℚ) = B i k
    rw [horder, hnums]
    exact matrix_exact w i k
  have h2 (k : Fin (w.data.order+1)) :
      (r.a2[k.val]! : ℚ)/(w.bd : ℚ) = B i k * (k.val : ℚ)^2 := by
    change ((powerRow r.a0)[k.val]! : ℚ)/(w.bd : ℚ) = _
    rw [powerRow_read r.a0 k.val (by simpa only [h0size] using k.isLt)]
    push_cast
    rw [mul_div_assoc, h0, mul_comm]
  have hdepth : 2*w.data.order < 2^packDepth := by cases w <;> decide +kernel
  have hm0 := rowMoment_of_checked_row w.data B 0 i j r.a0 (centerNums w) r.c0
    w.bd w.ud packDepth packBits h0size hdepth (fun k => by simpa using h0 k)
    (center_exact w) (heven ▸ hc.1)
  have hm2 := rowMoment_of_checked_row w.data B 2 i j r.a2 (centerNums w) r.c2
    w.bd w.ud packDepth packBits h2size hdepth h2 (center_exact w) (heven ▸ hc.2.1)
  have hj : j.val ∈ List.range (d.order+1) := List.mem_range.mpr (by simpa only [horder] using j.isLt)
  have hcorner := List.all_eq_true.mp hc.2.2 _ hj
  let q : ℤ := ((if i.val=j.val then (w.bd : ℤ) else 0)-r.a0[j.val]!) * (w.ud : ℤ)
  let D : ℤ := (w.bd*w.ud : Nat)
  let n : ℤ := (rowAccuracy w * (w.data.order+1) : Nat)
  let p0 := momentNumerator w.data.order r.c0 j.val
  let p2 := momentNumerator w.data.order r.c2 j.val
  let a := symbolAlpha w
  let s := (symbolHead w)[j.val]!
  have hcorner' : entryCornerOK q p0 p2 D n a.lo a.hi s.lo s.hi = true := by
    simpa only [entryCheck, d, prepared, q, D, n, p0, p2, a, s] using hcorner
  have hDn : 0 < D := by
    have hb : 0 < w.bd := by cases w <;> decide +kernel
    have hu : 0 < w.ud := by cases w <;> decide +kernel
    change (0 : ℤ) < ((w.bd*w.ud : Nat) : ℤ)
    exact_mod_cast Nat.mul_pos hb hu
  have hnn : 0 < n := by
    change (0 : ℤ) < ((rowAccuracy w * (w.data.order+1) : Nat) : ℤ)
    have hp : 0 < rowAccuracy w := by cases w <;> decide
    exact_mod_cast Nat.mul_pos hp (Nat.succ_pos w.data.order)
  have ha := symbolAlpha_sound w
  have hs := symbolHead_sound w j
  have bound := entryCornerOK_sound q p0 p2 D n a.lo a.hi s.lo s.hi
    hcorner' hDn hnn ha.1 ha.2 hs.1 hs.2
  have hm0R : (p0 : ℝ)/(D : ℝ) = (rowMoment w.data B 0 i j : ℝ) := by
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hm0
    simpa only [p0, D, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hr
  have hm2R : (p2 : ℝ)/(D : ℝ) = (rowMoment w.data B 2 i j : ℝ) := by
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hm2
    simpa only [p2, D, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hr
  have hqR : (q : ℝ)/(D : ℝ) = (if i=j then 1 else 0) - (B i j : ℝ) := by
    have hb : (w.bd : ℝ) ≠ 0 := by cases w <;> norm_num [WaveCase.bd, WhithamCompact.gridDen]
    have hu : (w.ud : ℝ) ≠ 0 := by cases w <;> norm_num [WaveCase.ud]
    have hB : (r.a0[j.val]! : ℝ)/(w.bd : ℝ) = (B i j : ℝ) := by
      have hr := congrArg (fun x : ℚ => (x : ℝ)) (h0 j)
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hr
    rw [← hB]
    by_cases hEq : i = j
    · simp only [q, D, hEq, ite_true, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
      field_simp
    · have hv : i.val ≠ j.val := fun hval => hEq (Fin.ext hval)
      simp only [q, D, hEq, hv, ite_false, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
        Int.cast_zero, Nat.cast_mul]
      field_simp
      ring
  rw [hqR, hm0R, hm2R] at bound
  simpa only [rawResidual, B, n, Int.cast_natCast] using bound

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
