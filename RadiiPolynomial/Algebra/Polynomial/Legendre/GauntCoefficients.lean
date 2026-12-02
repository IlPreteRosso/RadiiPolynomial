import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Rational Gaunt coefficients for normalized Legendre polynomials

The central-binomial formula computes the coefficient of a product. Extending
the binomial factors by zero to negative integer arguments lets one recurrence
cover the support boundaries.
-/

namespace RadiiPolynomial.Legendre
namespace GauntData

private def bin (z : ℤ) : ℚ :=
  if 0 ≤ z then (z.toNat.centralBinom : ℚ) else 0

private theorem bin_of_neg {z : ℤ} (hz : z < 0) : bin z = 0 := ite_eq_right (not_le.mpr hz)

@[simp] private theorem bin_nat (n : ℕ) : bin (n : ℤ) = n.centralBinom := by simp [bin]

@[simp] private theorem bin_zero : bin 0 = 1 := by norm_num [bin, Nat.centralBinom]

private theorem bin_nonneg (z : ℤ) : 0 ≤ bin z := by unfold bin; split <;> positivity

private theorem bin_pos {z : ℤ} (hz : 0 ≤ z) : 0 < bin z := by
  rw [bin, ite_eq_left hz]
  exact_mod_cast Nat.centralBinom_pos z.toNat

private theorem bin_step (z : ℤ) :
    ((z:ℚ)+1) * bin (z+1) = 2*(2*(z:ℚ)+1) * bin z := by
  by_cases h : 0 ≤ z
  · lift z to ℕ using h with n
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, bin_nat, bin_nat]
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  · by_cases he : z = -1
    · subst z
      norm_num [bin]
    · rw [bin_of_neg (by omega : z+1 < 0), bin_of_neg (by omega : z < 0)]
      ring

private theorem odd_ne (z : ℤ) : 2*(z:ℚ)+1 ≠ 0 := by
  exact_mod_cast (show 2*z+1 ≠ 0 by omega)

private theorem bin_back (z : ℤ) : bin z = ((z:ℚ)+1)/(2*(2*(z:ℚ)+1))*bin (z+1) := by
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num) (odd_ne z))]
  linear_combination -(bin_step z)

private theorem bin_prev (z : ℤ) : bin (z-1) = (z:ℚ)/(2*(2*(z:ℚ)-1))*bin z := by
  convert bin_back (z-1) using 1
  push_cast
  ring_nf

private def denom (s : ℤ) : ℚ := ((2*(s:ℚ)+1)*bin s)⁻¹

private theorem denom_step {s : ℤ} (hs : 0 < s) :
    denom (s-1) = (2*(2*(s:ℚ)+1)/(s:ℚ)) * denom s := by
  have h0 : (s:ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : 2*(s:ℚ)-1 ≠ 0 := by exact_mod_cast (show 2*s-1 ≠ 0 by omega)
  have h2 := (bin_pos hs.le).ne'
  unfold denom
  rw [bin_prev]
  push_cast
  have h3 := odd_ne s
  field_simp (disch := first | assumption | positivity | solve_by_elim | grind)
  ring

/-- Triangle coordinates for the half-perimeter s. -/
private def triangle (s a b c : ℤ) : ℚ := bin a * bin b * bin c * denom s

/-- Kernel before multiplying by 2k+1. -/
def kernel (m n k : ℤ) : ℚ :=
  if (m+n+k)%2 = 0 then
    let s := (m+n+k)/2
    triangle s (s-m) (s-n) (s-k)
  else 0

/-- Signed-index version used by the recurrence at its boundaries. -/
def coeff (m n k : ℤ) : ℚ := (2*(k:ℚ)+1) * kernel m n k

private theorem denom_nonneg (s : ℤ) : 0 ≤ denom s := by
  by_cases hs : 0 ≤ s
  · have hs' : (0 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    exact inv_nonneg.mpr (mul_nonneg (by positivity) (bin_nonneg _))
  · simp [denom, bin_of_neg (lt_of_not_ge hs)]

private theorem triangle_nonneg (s a b c : ℤ) : 0 ≤ triangle s a b c := by
  unfold triangle
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (bin_nonneg _) (bin_nonneg _)) (bin_nonneg _))
    (denom_nonneg _)

private theorem coeff_nonneg (m n k : ℤ) : 0 ≤ coeff m n k := by
  unfold coeff kernel
  split
  · rename_i hParity
    let s : ℤ := (m + n + k) / 2
    change 0 ≤ (2 * (k : ℚ) + 1) * triangle s (s - m) (s - n) (s - k)
    by_cases hk : 0 ≤ k
    · have hk' : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      exact mul_nonneg (by positivity) (triangle_nonneg _ _ _ _)
    · -- The two complementary half-indices sum to k in an even row.
      have hs : 2 * s = m + n + k := by dsimp [s]; omega
      have hneg : s - m < 0 ∨ s - n < 0 := by omega
      rcases hneg with h | h
      · simp [triangle, bin_of_neg h]
      · simp [triangle, bin_of_neg h]
  · simp

/-- The rational identity underlying the four adjacent Gaunt coefficients. -/
private theorem triangle_relation (a b c : ℤ) (hs : 0 < a+b+c) :
    ((b:ℚ)+c) * (2*((a:ℚ)+b)+1) * triangle (a+b+c) a b c =
      (2*((b:ℚ)+c)-1) *
        (((a:ℚ)+b) * triangle (a+b+c-1) a (b-1) c +
        ((a:ℚ)+b+1) * triangle (a+b+c) (a+1) b (c-1)) -
      ((b:ℚ)+c-1) * (2*((a:ℚ)+b)+1) * triangle (a+b+c-1) (a+1) (b-1) (c-1) := by
  unfold triangle
  rw [bin_back a, bin_prev b, bin_prev c, denom_step hs]
  push_cast
  have hA := odd_ne a
  have hB : 2*(b:ℚ)-1 ≠ 0 := by exact_mod_cast (show 2*b-1 ≠ 0 by omega)
  have hC : 2*(c:ℚ)-1 ≠ 0 := by exact_mod_cast (show 2*c-1 ≠ 0 by omega)
  have hS : (a:ℚ)+b+c ≠ 0 := by exact_mod_cast hs.ne'
  field_simp (disch := first | assumption | positivity | solve_by_elim | grind)
  ring

private theorem kernel_of_parity (m n k s : ℤ) (h : m+n+k = 2*s) :
    kernel m n k = triangle s (s-m) (s-n) (s-k) := by
  unfold kernel
  have hp : (m+n+k)%2 = 0 := by omega
  have hd : (m+n+k)/2 = s := by omega
  simp only [ite_eq_left hp, hd]

private theorem kernel_of_odd {m n k : ℤ} (h : (m+n+k)%2 ≠ 0) : kernel m n k = 0 := by
  simp [kernel, h]

/-- The kernel vanishes above the sum of the input degrees. -/
theorem kernel_of_gt {m n k : ℤ} (h : m+n < k) : kernel m n k = 0 := by
  unfold kernel
  split
  · unfold triangle
    have hc : (m+n+k)/2 - k < 0 := by omega
    simp [bin_of_neg hc]
  · rfl

private theorem zero_row (n k : ℕ) : coeff 0 n k = if k=n then 1 else 0 := by
  by_cases he : k=n
  · subst k
    unfold coeff
    rw [kernel_of_parity _ _ _ n (by omega)]
    simp [triangle, denom, Nat.centralBinom_ne_zero]
    exact mul_inv_cancel₀ (by positivity)
  · simp only [ite_eq_right he]
    by_cases h : n<k
    · simp [coeff, kernel_of_gt (m := 0) (n := (n : ℤ)) (by omega : (0:ℤ)+n<k)]
    · unfold coeff kernel
      split
      · unfold triangle
        have hneg : ((0:ℤ)+n+k)/2 - n < 0 := by omega
        dsimp only
        rw [bin_of_neg hneg]
        ring
      · ring

/-- The coefficient recurrence includes vanishing boundary rows and columns. -/
private theorem coeff_recur_int (m n k : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hk : 0 ≤ k) :
    ((m:ℚ)+1) * coeff (m+1) n k =
      (2*(m:ℚ)+1) * ((k:ℚ) * kernel m n (k-1) + ((k:ℚ)+1) * kernel m n (k+1)) -
      (m:ℚ) * coeff (m-1) n k := by
  unfold coeff
  by_cases h : (m+1+n+k)%2 = 0
  · let s : ℤ := (m+1+n+k)/2
    have hs : m+1+n+k = 2*s := by dsimp [s]; omega
    let a := s-(m+1)
    let b := s-n
    let c := s-k
    have ht : a+b+c = s := by dsimp [a,b,c]; omega
    have hsp : 0 < a+b+c := by omega
    have hm' : m=b+c-1 := by dsimp [b,c]; omega
    have hk' : k=a+b := by dsimp [a,b]; omega
    have h1 : kernel (m+1) n k = triangle (a+b+c) a b c := by
      rw [kernel_of_parity _ _ _ s hs, ht]
    have h2 : kernel m n (k-1) = triangle (a+b+c-1) a (b-1) c := by
      rw [kernel_of_parity _ _ _ (s-1) (by omega), ht]
      unfold a b c
      congr 1 <;> omega
    have h3 : kernel m n (k+1) = triangle (a+b+c) (a+1) b (c-1) := by
      rw [kernel_of_parity _ _ _ s (by omega), ht]
      unfold a b c
      congr 1 <;> omega
    have h4 : kernel (m-1) n k = triangle (a+b+c-1) (a+1) (b-1) (c-1) := by
      rw [kernel_of_parity _ _ _ (s-1) (by omega), ht]
      unfold a b c
      congr 1 <;> omega
    rw [h1,h2,h3,h4,hm',hk']
    push_cast
    linear_combination triangle_relation a b c hsp
  · rw [kernel_of_odd h, kernel_of_odd (m:=m) (n:=n) (k:=k-1) (by omega),
      kernel_of_odd (m:=m) (n:=n) (k:=k+1) (by omega),
      kernel_of_odd (m:=m-1) (n:=n) (k:=k) (by omega)]
    ring

/-- Gaunt recurrence on natural degrees, with the boundary arithmetic resolved. -/
theorem coeff_recur (m n k : ℕ) :
    ((m:ℚ)+1) * coeff (m+1:ℕ) n k =
      (2*(m:ℚ)+1) * ((k:ℚ) * kernel m n (k-1:ℕ) + ((k:ℚ)+1) * kernel m n (k+1:ℕ)) -
      (m:ℚ) * coeff (m-1:ℕ) n k := by
  have h := coeff_recur_int (m:ℤ) n k (by exact_mod_cast Nat.zero_le m)
    (by exact_mod_cast Nat.zero_le n) (by exact_mod_cast Nat.zero_le k)
  cases m <;> cases k <;> push_cast at h ⊢ <;> simpa using h

end GauntData

/-- The exact normalized Legendre product coefficient, indexed by natural degrees. -/
def gaunt (m n k : ℕ) : ℚ := GauntData.coeff m n k

/-- The exact coefficients of each normalized product row are nonnegative. -/
theorem gaunt_nonneg (m n k : ℕ) : 0 ≤ gaunt m n k :=
  GauntData.coeff_nonneg m n k

/-- A product of degrees `m` and `n` has no coefficient above `m + n`. -/
theorem gaunt_eq_zero_of_add_lt {m n k : ℕ} (h : m + n < k) :
    gaunt m n k = 0 := by
  rw [gaunt, GauntData.coeff, GauntData.kernel_of_gt (by exact_mod_cast h), mul_zero]

/-- Multiplication by the degree-zero atom preserves every marked coefficient. -/
theorem gaunt_zero_left (n k : ℕ) : gaunt 0 n k = if k = n then 1 else 0 :=
  GauntData.zero_row n k

end RadiiPolynomial.Legendre
