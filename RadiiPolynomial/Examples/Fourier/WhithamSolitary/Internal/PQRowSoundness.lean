import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQCheck
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.PQMoment

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary
open scoped BigOperators

private theorem pqEntry_from_cap (w : WaveCase) (i : Fin (w.data.order+1))
    (caps : Array ℤ) (s : Fin w.data.order)
    (h : pqCapCheck (prepared w) (symbolTail w) (products (prepared w) i.val) caps s.val = true) :
    |pqValue w i (w.data.order+1+s.val)| ≤ (caps[s.val]! : ℝ) / (symbolGrid : ℝ) := by
  let r := products (prepared w) i.val
  let j := w.data.order+1+s.val
  let p0 := r.c0[w.data.order+j]?.getD 0
  let p2 := r.c2[w.data.order+j]?.getD 0
  let D : ℤ := (w.bd*w.ud : Nat)
  let a := symbolAlpha w
  let b := (symbolTail w)[s.val]!
  have hcheck : pqEntryOK p0 p2 D caps[s.val]! a.lo a.hi b.lo b.hi = true := by
    simpa only [pqCapCheck, prepared, r, j, p0, p2, D, a, b] using h
  have hD : 0 < D := by
    change (0 : ℤ) < ((w.bd*w.ud : Nat) : ℤ)
    have hb : 0 < w.bd := by cases w <;> decide +kernel
    have hu : 0 < w.ud := by cases w <;> decide +kernel
    exact_mod_cast Nat.mul_pos hb hu
  have ha := symbolAlpha_sound w
  have hb := symbolTail_sound w s
  have bound := pqEntryOK_sound p0 p2 D caps[s.val]! a.lo a.hi b.lo b.hi
    hcheck hD ha.1 ha.2 hb.1 hb.2
  have hj : w.data.order < j := by dsimp only [j]; omega
  have hwide : j ≤ 2*w.data.order := by
    dsimp only [j]
    have hsize := s.isLt
    omega
  have h0 : (p0 : ℝ)/(D : ℝ) = (extendedMoment w 0 i j : ℝ) := by
    have hm := congrArg (fun x : ℚ => (x : ℝ)) (actual_pq_moment0 w i j hj hwide)
    simpa only [p0, r, D, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hm
  have h2 : (p2 : ℝ)/(D : ℝ) = (extendedMoment w 2 i j : ℝ) := by
    have hm := congrArg (fun x : ℚ => (x : ℝ)) (actual_pq_moment2 w i j hj hwide)
    simpa only [p2, r, D, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using hm
  rw [h0, h2] at bound
  simpa only [pqValue, j] using bound

private theorem pqCapMass_cast (n : Nat) (caps : Array ℤ) :
    (pqCapMass n caps : ℝ) = ∑ s : Fin n, (caps[s.val]! : ℝ)^2 := by
  have hr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp [List.finRange]
  have hm : (List.range n).map (fun s => caps[s]!^2) =
      List.ofFn (fun s : Fin n => caps[s.val]!^2) := by
    rw [List.ofFn_eq_map, ← hr, List.map_map]
    rfl
  rw [pqCapMass, hm, List.sum_ofFn]
  push_cast
  rfl

theorem pqRowCheck_sound (w : WaveCase) (i : Fin (w.data.order+1))
    (h : pqRowCheck (prepared w) (symbolTail w) (pqRowBudgets w) i.val = true) :
    (∑ s : Fin w.data.order, (pqValue w i (w.data.order+1+s.val))^2) ≤
      ((pqRowBudgets w)[i.val]! : ℝ) / (pqMassScale : ℝ) := by
  let d := prepared w
  let r := products d i.val
  let caps := pqCaps d (symbolTail w) r
  have horder : d.order = w.data.order := by simp only [d, prepared]
  have hc := pq_checked_parts d (symbolTail w) (pqRowBudgets w) i.val h
  change (List.range d.order).all (pqCapCheck d (symbolTail w) r caps) = true ∧
    pqCapMass d.order caps * pqMassScale ≤ ((pqRowBudgets w)[i.val]! : ℤ)*symbolGrid^2 at hc
  rw [horder] at hc
  have hentry (s : Fin w.data.order) :
      |pqValue w i (w.data.order+1+s.val)| ≤ (caps[s.val]! : ℝ) / (symbolGrid : ℝ) :=
    pqEntry_from_cap w i caps s (List.all_eq_true.mp hc.1 s.val (List.mem_range.mpr s.isLt))
  have hGrid : 0 < (symbolGrid : ℝ) := by norm_num [symbolGrid]
  have hScale : 0 < (pqMassScale : ℝ) := by norm_num [pqMassScale]
  have hMass : (pqCapMass w.data.order caps : ℝ) * (pqMassScale : ℝ) ≤
      ((pqRowBudgets w)[i.val]! : ℝ)*(symbolGrid : ℝ)^2 := by
    exact_mod_cast hc.2
  calc
    _ ≤ ∑ s : Fin w.data.order, ((caps[s.val]! : ℝ)/(symbolGrid : ℝ))^2 := by
      apply Finset.sum_le_sum
      intro s _
      rw [← sq_abs (pqValue w i (w.data.order+1+s.val))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry s) 2
    _ = (pqCapMass w.data.order caps : ℝ)/(symbolGrid : ℝ)^2 := by
      simp only [div_pow, ← Finset.sum_div, pqCapMass_cast]
    _ ≤ _ := (div_le_div_iff₀ (pow_pos hGrid _) hScale).mpr hMass

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
